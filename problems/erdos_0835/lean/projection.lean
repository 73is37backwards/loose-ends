module

public import problems.erdos_0835.lean.transversal

/-!
# From local propagation to exponential support

The counting step of Theorem 6 in the archived paper on signed colorings. A marked column traces
an exceptional block outside a fixed block. The input is the local
one-step or two-step alternative, proved separately in the paper.
-/

@[expose] public section

namespace Erdos835.Projection
open Finset
variable {α : Type*} [DecidableEq α] {Y : Finset α}
  {M : Finset (Finset α)} {h : ℕ}

/-- An extension by one stays inside L. An extension by two may
use one point outside L. Neither has to contain the original set. -/
def Propagates (Y : Finset α) (M : Finset (Finset α)) (h : ℕ) :=
  ∀ J ∈ M, J.card < 2*h → ∀ L ⊆ Y, J ⊆ L → 2*J.card+1 ≤ L.card →
    ∃ K ∈ M, (K.card = J.card+1 ∧ K ⊆ L) ∨
      (K.card = J.card+2 ∧ (K \ L).card ≤ 1)

private lemma reach (sub : ∀ J ∈ M, J ⊆ Y) (step : Propagates Y M h)
    {T : Finset α} (ht : T ⊆ Y) (size : T.card = 4*h)
    {J : Finset α} (hj : J ∈ M) (bound : J.card ≤ 2*h+1)
    (miss : 2*(J \ T).card ≤ J.card) :
    ∃ K ∈ M, 2*h ≤ K.card ∧ K.card ≤ 2*h+1 ∧ (K \ T).card ≤ h := by
  by_cases done : 2*h ≤ J.card
  · exact ⟨J, hj, done, bound, by omega⟩
  have large := card_le_card (show T ⊆ T ∪ J from subset_union_left)
  obtain ⟨K,hk,alt⟩ := step J hj (by omega) (T ∪ J) (union_subset ht (sub _ hj))
    subset_union_right (by omega)
  rcases alt with ⟨eq,inc⟩ | ⟨eq,out⟩
  · have le := card_le_card (show K \ T ⊆ J \ T by
      intro x hx
      simp only [mem_sdiff] at hx ⊢
      exact ⟨(mem_union.mp (inc hx.1)).resolve_left hx.2, hx.2⟩)
    exact reach sub step ht size hk (by omega) (by omega)
  · have le := (card_le_card (show K \ T ⊆ (J \ T) ∪ (K \ (T ∪ J)) by
      intro x hx
      simp only [mem_sdiff,mem_union] at hx ⊢
      by_cases xj : x ∈ J
      · exact Or.inl ⟨xj,hx.2⟩
      · exact Or.inr ⟨hx.1,fun u => xj (u.resolve_left hx.2)⟩)).trans (card_union_le _ _)
    exact reach sub step ht size hk (by omega) (by omega)
termination_by 2*h+1-J.card
decreasing_by all_goals omega

private lemma ratio {n t a : ℕ} (ht : 8*t ≤ n) (ha : a ≤ t) :
    8^a * (n-a).choose (t-a) ≤ n.choose t := by
  induction a generalizing n t with
  | zero => simp
  | succ a ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [Nat.succ_sub_succ_eq_sub]
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
        rw [← Nat.add_one_mul_choose_eq, pow_succ]
        calc
          _ = 8*(t+1) * (8^a * (n-a).choose (t-a)) := by rw [Nat.succ_eq_add_one]; ring
          _ ≤ (n+1)*n.choose t := Nat.mul_le_mul ht (ih (by omega) (by omega))

private def cover (Y : Finset α) (h : ℕ) (H : Finset α) :=
  (Y.powersetCard (4*h)).filter (fun T => H ⊆ T)

private lemma cover_bound {H : Finset α} (hy : H ⊆ Y) (hh : H.card = h) :
    (cover Y h H).card ≤ (Y.card-h).choose (4*h-h) := by
  rw [← hh, ← card_sdiff_of_subset hy, ← card_powersetCard]
  apply card_le_card_of_injOn (fun T => T \ H)
  · intro T ht
    obtain ⟨hm,hs⟩ := mem_filter.mp ht
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp hm
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff sub (Subset.refl _),
      by rw [card_sdiff_of_subset hs,eq]⟩
  · intro T ht U hu eq
    dsimp only at eq
    rw [← sdiff_union_of_subset (mem_filter.mp ht).2, eq,
      sdiff_union_of_subset (mem_filter.mp hu).2]

/-- Every family satisfying the local rule has exponentially many members
on the two terminal levels. -/
theorem exponential (hy : 32*h ≤ Y.card) (sub : ∀ J ∈ M, J ⊆ Y)
    (start : ∅ ∈ M) (step : Propagates Y M h) :
    2^h ≤ (M.filter (fun J => 2*h ≤ J.card ∧ J.card ≤ 2*h+1)).card := by
  let F := M.filter (fun J => 2*h ≤ J.card ∧ J.card ≤ 2*h+1)
  have ex (J : Finset α) : ∃ K ⊆ J, K.card = min (2*h) J.card :=
    exists_subset_card_eq (min_le_right _ _)
  choose trim trsub trsize using ex
  let C := (Y.card-h).choose (4*h-h)
  let hits (J : Finset α) := ((trim J).powersetCard h).biUnion (cover Y h)
  have bound (J) (hj : J ∈ F) : (hits J).card ≤ 2^(2*h) * C := by
    obtain ⟨hjm,low,_⟩ := mem_filter.mp hj
    have le : ((trim J).powersetCard h).card ≤ 2^(2*h) := by
      have hh := card_le_card (show (trim J).powersetCard h ⊆ (trim J).powerset by
        intro H ht
        exact mem_powerset.mpr (mem_powersetCard.mp ht).1)
      rwa [card_powerset,trsize,min_eq_left low] at hh
    refine le_trans (card_biUnion_le_card_mul _ _ C ?_) (Nat.mul_le_mul_right _ le)
    intro H hH
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hH
    exact cover_bound (hs.trans ((trsub J).trans (sub _ hjm))) he
  have inc : Y.powersetCard (4*h) ⊆ F.biUnion hits := by
    intro T ht
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ht
    obtain ⟨J,hj,low,high,out⟩ := reach sub step hs he start (by simp) (by simp)
    have le := card_le_card (show trim J \ T ⊆ J \ T from
      sdiff_subset_sdiff (trsub J) (Subset.refl _))
    have sz := card_inter_add_card_sdiff (trim J) T
    rw [trsize,min_eq_left low] at sz
    obtain ⟨H,hH,hh⟩ := exists_subset_card_eq (show h ≤ (trim J ∩ T).card by omega)
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,low,high⟩,mem_biUnion.mpr
      ⟨H, mem_powersetCard.mpr ⟨hH.trans inter_subset_left,hh⟩,
      mem_filter.mpr ⟨ht,hH.trans inter_subset_right⟩⟩⟩
  have upper := (card_le_card inc).trans (card_biUnion_le_card_mul F hits _ bound)
  rw [card_powersetCard] at upper
  have lower : 8^h * C ≤ Y.card.choose (4*h) := ratio (by omega) (by omega)
  have pos : 0 < C := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(2*h) * C by positivity)
  rw [← mul_assoc, ← pow_add, show h+2*h = 3*h by omega, pow_mul]
  exact lower.trans upper

end Erdos835.Projection

#print axioms Erdos835.Projection.exponential
