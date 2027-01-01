module
public import problems.erdos_sarkozy_nonbasis_dimension.lean.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace NonbasisDimension
open Finset

def sumGraph (n : ℕ) (S : Finset ℕ) (y z : ℕ) : Prop :=
  y ≠ z ∧ ∃ x ∈ S, x+y+z=n

instance sumGraphDecidable (n : ℕ) (S : Finset ℕ) : DecidableRel (sumGraph n S) := by
  intro y z
  unfold sumGraph
  infer_instance

theorem sumGraph_symm (n : ℕ) (S : Finset ℕ) :
    ∀ y z, sumGraph n S y z → sumGraph n S z y := by
  intro y z h
  obtain ⟨hne,x,hx,he⟩ := h
  exact ⟨Ne.symm hne,x,hx,by omega⟩

theorem sumGraph_irrefl (n : ℕ) (S : Finset ℕ) : ∀ y, ¬ sumGraph n S y y := by
  intro y h
  exact h.1 rfl

theorem sumGraph_independent {A : Set ℕ} {n : ℕ} {S I : Finset ℕ}
    (hn : ¬ kSum A 3 n) (hS : ∀ x∈S, x∈A) (hI : ∀ y∈I,y∈A) :
    ∀ y∈I, ∀ z∈I, ¬ sumGraph n S y z := by
  intro y hy z hz h
  obtain ⟨_,x,hx,he⟩ := h
  exact hn (he ▸ kSum_three_intro (hS x hx) (hI y hy) (hI z hz))

theorem degree_upper (n : ℕ) (S V : Finset ℕ) (y : ℕ) :
    (V.filter (sumGraph n S y)).card ≤ S.card := by
  calc
    (V.filter (sumGraph n S y)).card ≤ (S.image (fun x => n-x-y)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨_,hne,x,hx,he⟩ := mem_filter.mp hz
      exact mem_image.mpr ⟨x,hx,by omega⟩
    _ ≤ S.card := card_image_le

theorem degree_lower {n t y : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range (t+1)) (hy : y≤n-t) (ht : t≤n) :
    S.card-1 ≤ ((range (n+1)).filter (sumGraph n S y)).card := by
  let E := S.erase (n-(y+y))
  have hecard : S.card-1 ≤ E.card := by
    by_cases h : n-(y+y)∈S
    · simp [E, card_erase_of_mem h]
    · simp [E, erase_eq_of_notMem h]
  have hinj : Set.InjOn (fun x : ℕ => n-x-y) (↑E : Set ℕ) := by
    intro x hx z hz he
    have hxS := hS (mem_erase.mp hx).2
    have hzS := hS (mem_erase.mp hz).2
    simp only [mem_range] at hxS hzS
    change n-x-y = n-z-y at he
    omega
  calc
    S.card-1 ≤ E.card := hecard
    _ = (E.image (fun x => n-x-y)).card := (card_image_of_injOn hinj).symm
    _ ≤ ((range (n+1)).filter (sumGraph n S y)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hne,hxS⟩ := mem_erase.mp hx
      have hxT := hS hxS
      simp only [mem_range] at hxT
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, x,hxS,by omega⟩
      omega

private theorem degree_partition (adj : ℕ→ℕ→Prop) [DecidableRel adj]
    (V C : Finset ℕ) (hC : C ⊆ V) (y : ℕ) :
    (V.filter (adj y)).card = (C.filter (adj y)).card + ((V\C).filter (adj y)).card := by
  have hdis : Disjoint (C.filter (adj y)) ((V\C).filter (adj y)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
  have hu : (C.filter (adj y)) ∪ ((V\C).filter (adj y)) = V.filter (adj y) := by
    ext x
    simp only [mem_union,mem_filter,mem_sdiff]
    constructor
    · rintro (⟨hc,ha⟩|⟨⟨hv,_⟩,ha⟩)
      · exact ⟨hC hc,ha⟩
      · exact ⟨hv,ha⟩
    · rintro ⟨hv,ha⟩
      by_cases hc : x ∈ C
      · exact Or.inl ⟨hc,ha⟩
      · exact Or.inr ⟨⟨hv,hc⟩,ha⟩
  rw [← hu,card_union_of_disjoint hdis]

private theorem cross_degree_eq (adj : ℕ→ℕ→Prop) [DecidableRel adj]
    (hs : ∀ x y,adj x y → adj y x) (B C : Finset ℕ) :
    ∑ y ∈ B,(C.filter (adj y)).card = ∑ z ∈ C,(B.filter (adj z)).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro y hy
  have h : adj y z ↔ adj z y := ⟨hs y z,hs z y⟩
  simp [h]

theorem sum_degree_remove (adj : ℕ→ℕ→Prop) [DecidableRel adj]
    (hs : ∀ x y, adj x y→adj y x) (V C : Finset ℕ) (hC : C⊆V)
    (m : ℕ) (hm : ∀ y∈V,(V.filter (adj y)).card≤m) :
    ∑ y∈V,(V.filter (adj y)).card ≤ ∑ y∈C,(C.filter (adj y)).card + 2*m*(V.card-C.card) := by
  classical
  have hd : Disjoint C (V\C) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hy).2 hx
  have hu : C ∪ (V\C)=V := union_sdiff_of_subset hC
  have hdcard : (V\C).card = V.card-C.card := card_sdiff_of_subset hC
  have hsum : ∑ y∈V,(V.filter (adj y)).card =
      ∑ y∈C,(V.filter (adj y)).card + ∑ y∈V\C,(V.filter (adj y)).card := by
    rw [← sum_union hd,hu]
  have h1 : ∑ y∈V\C,(V.filter (adj y)).card ≤ m*(V.card-C.card) := by
    calc
      _ ≤ ∑ _y∈V\C,m := sum_le_sum (fun y hy => hm y (mem_sdiff.mp hy).1)
      _ = _ := by simp [hdcard,mul_comm]
  have h2 : ∑ y∈V\C,(C.filter (adj y)).card ≤ m*(V.card-C.card) := by
    apply le_trans _ h1
    exact sum_le_sum (fun y _ => card_le_card (filter_subset_filter _ hC))
  have hCsum : ∑ y∈C,(V.filter (adj y)).card =
      ∑ y∈C,(C.filter (adj y)).card + ∑ y∈V\C,(C.filter (adj y)).card := by
    simp_rw [degree_partition adj V C hC]
    rw [sum_add_distrib, cross_degree_eq adj hs C (V\C)]
  rw [hsum,hCsum]
  have he : 2*m*(V.card-C.card) = m*(V.card-C.card)+m*(V.card-C.card) := by ring
  rw [he]
  omega

theorem residual_size {n t m d : ℕ} {S C : Finset ℕ} (ht : t≤n)
    (hS : S ⊆ range (t+1)) (hm : S.card=m) (hm0 : 1≤m)
    (hC : C ⊆ range (n+1)) (hd : ∀ y∈C,(C.filter (sumGraph n S y)).card < d) :
    2*m*C.card ≤ m*(n+1+t)+(d+1)*(n+1) := by
  let V := range (n+1)
  have hlo : (n-t+1)*(m-1) ≤ ∑ y∈V,(V.filter (sumGraph n S y)).card := by
    calc
      _ = ∑ _y∈range (n-t+1), (m-1) := by simp
      _ ≤ ∑ y∈range (n-t+1),(V.filter (sumGraph n S y)).card := by
        apply sum_le_sum
        intro y hy
        have hy' : y ≤ n-t := by simpa [mem_range] using hy
        simpa [hm,V] using degree_lower hS hy' ht
      _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))
  have hhi := sum_degree_remove (sumGraph n S) (sumGraph_symm n S) V C hC m
    (fun y _ => hm ▸ degree_upper n S V y)
  have hdeg : ∑ y∈C,(C.filter (sumGraph n S y)).card ≤ d*(n+1) := by
    calc
      _ ≤ ∑ _y∈C,d := sum_le_sum (fun y hy => Nat.le_of_lt (hd y hy))
      _ = C.card*d := by simp
      _ ≤ (n+1)*d := Nat.mul_le_mul_right d (by simpa using card_le_card hC)
      _ = _ := mul_comm _ _
  have hCc : C.card≤n+1 := by simpa using card_le_card hC
  have hhi' := le_trans hlo hhi
  simp only [V,card_range] at hhi'
  have hx : (n-t+1)*(m-1) + (n-t+1) = (n-t+1)*m := by
    calc
      _ = (n-t+1)*(m-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hm0]
  have hnat : n-t+1 + t = n+1 := by omega
  have hmul := congrArg (fun x : ℕ => m*x) hnat
  have hmul₂ : 2*m*(n+1-C.card) + 2*m*C.card = 2*m*(n+1) := by
    rw [← mul_add, Nat.sub_add_cancel hCc]
  nlinarith [Nat.zero_le (m*t), Nat.zero_le (n-t+1)]

end NonbasisDimension
