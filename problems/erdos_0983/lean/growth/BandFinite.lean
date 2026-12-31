module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic
@[expose] public section

namespace Erdos983Intermediate.Critical
open Finset
open scoped BigOperators

noncomputable def injTuples {d : ℕ} (B : Fin d → Finset ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset B).filter Function.Injective

theorem mem_injTuples {d : ℕ} {B : Fin d→Finset ℕ} {v : Fin d→ℕ} :
    v ∈ injTuples B ↔ (∀ i, v i∈B i) ∧ Function.Injective v := by
  classical
  simp [injTuples, Fintype.mem_piFinset]

theorem injTuples_card_lower {d : ℕ} (B : Fin d→Finset ℕ) :
    ∏ i, ((B i).card-d) ≤ (injTuples B).card := by
  classical
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    apply Finset.card_pos.mpr
    refine ⟨Fin.elim0, mem_injTuples.mpr ⟨fun i => Fin.elim0 i, ?_⟩⟩
    intro i
    exact Fin.elim0 i
  | succ d ih =>
    let tailB (x:ℕ) : Fin d→Finset ℕ := fun i => (B i.succ).erase x
    let T := (B 0).sigma (fun x => injTuples (tailB x))
    have hc : T.card = (injTuples B).card := by
      refine Finset.card_bij (fun z _ => Fin.cons z.1 z.2) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hx,hv⟩ := Finset.mem_sigma.mp hz
        obtain ⟨hvm,hvi⟩ := mem_injTuples.mp hv
        refine mem_injTuples.mpr ⟨?_,?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hx
          · simpa using (Finset.mem_erase.mp (hvm j)).2
        · intro i j hij
          revert hij
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
            exact (Finset.mem_erase.mp (hvm j')).1 (by simpa using hij.symm) |>.elim
          · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
            · exact (Finset.mem_erase.mp (hvm i')).1 (by simpa using hij) |>.elim
            · exact congrArg Fin.succ (hvi (by simpa using hij))
      · intro a ha b hb he
        have h1 := congrFun he 0
        have h2 := congrArg Fin.tail he
        simp only [Fin.cons_zero] at h1
        simp only [Fin.tail_cons] at h2
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro v hv
        obtain ⟨hm,hi⟩ := mem_injTuples.mp hv
        refine ⟨⟨v 0, Fin.tail v⟩, ?_, Fin.cons_self_tail v⟩
        refine Finset.mem_sigma.mpr ⟨hm 0,mem_injTuples.mpr ⟨?_,?_⟩⟩
        · intro i
          refine Finset.mem_erase.mpr ⟨?_,hm i.succ⟩
          intro H
          exact Fin.succ_ne_zero i (hi H)
        · intro i j H
          exact Fin.succ_injective d (hi H)
    rw [← hc, Finset.card_sigma, Fin.prod_univ_succ]
    refine (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans ?_
    calc
      _ = ∑ x ∈ B 0, (∏ i : Fin d, ((B i.succ).card-(d+1))) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => ?_)
    refine le_trans ?_ (ih (tailB x))
    apply Finset.prod_le_prod
    intro i hi
    dsimp [tailB]
    by_cases h : x ∈ B i.succ
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega

noncomputable def bandPatterns (d w σ : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin d => Finset.range (w+1))).filter
    (fun s => ∑ i, s i = σ)

theorem mem_bandPatterns {d w σ : ℕ} {s : Fin d→ℕ} :
    s ∈ bandPatterns d w σ ↔ (∀ i, s i≤w) ∧ (∑ i, s i = σ) := by
  classical
  simp [bandPatterns, Fintype.mem_piFinset]

theorem band_pattern_pigeonhole (d w : ℕ) :
    ∃ σ≤d*w, (w+1)^d ≤ (d*w+1)*(bandPatterns d w σ).card := by
  classical
  let T := Fintype.piFinset (fun _ : Fin d => Finset.range (w+1))
  let U := Finset.range (d*w+1)
  obtain ⟨σ,hσ,hmax⟩ := Finset.exists_max_image U (fun j => (bandPatterns d w j).card)
    (by refine ⟨0,?_⟩; simp [U])
  refine ⟨σ,by simpa [U,Nat.lt_succ_iff] using hσ,?_⟩
  have hmap : Set.MapsTo (fun s : Fin d→ℕ => ∑ i, s i) ↑T ↑U := by
    intro s hs
    change s∈T at hs
    change (∑ i, s i) ∈ U
    change (∑ i, s i) ∈ Finset.range (d*w+1)
    rw [Finset.mem_range,Nat.lt_succ_iff]
    calc
      _ ≤ ∑ _i : Fin d, w := Finset.sum_le_sum (fun i _ => by
        simpa [Nat.lt_succ_iff] using (Fintype.mem_piFinset.mp hs i))
      _ = _ := by simp
  have H := Finset.card_eq_sum_card_fiberwise hmap
  have hT : T.card=(w+1)^d := by simp [T,Fintype.card_piFinset]
  rw [← hT,H]
  calc
    _ = ∑ j ∈ U, (bandPatterns d w j).card := rfl
    _ ≤ ∑ j ∈ U, (bandPatterns d w σ).card := Finset.sum_le_sum (fun j hj => hmax j hj)
    _ = _ := by simp [U]

noncomputable def primeProductFamily (P : Finset ℕ) (d n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (P.powersetCard d).filter (fun E => ∏ p ∈ E, p ≤ n)

/-- The orderings of a set of size d are counted at most d! times, even when
we simultaneously count a band pattern, because bands are disjoint. -/
theorem band_family_weight_lower (P : Finset ℕ) (d n w σ : ℕ)
    (B : ℕ→Finset ℕ) (hsub : ∀ j≤w, B j ⊆ P)
    (hdisj : ∀ i≤w, ∀ j≤w, i≠j → Disjoint (B i) (B j))
    (hprod : ∀ s ∈ bandPatterns d w σ, ∀ v ∈ injTuples (fun i => B (s i)), ∏ i, v i ≤ n)
    (K : ℝ) (hK : 0≤K) (hsize : ∀ j≤w, K*(2:ℝ)^j ≤ ((B j).card-d:ℕ)) :
    ((bandPatterns d w σ).card:ℝ)*K^d*(2:ℝ)^σ ≤
      (d.factorial:ℝ)*(primeProductFamily P d n).card := by
  classical
  let F := bandPatterns d w σ
  let T := F.sigma (fun s => injTuples (fun i => B (s i)))
  let E := primeProductFamily P d n
  let supp : (_ : Fin d→ℕ) × (Fin d→ℕ) → Finset ℕ := fun z => Finset.univ.image z.2
  have ht : ∀ z ∈ T, (∀ i, z.1 i≤w ∧ z.2 i∈B (z.1 i)) ∧ Function.Injective z.2 := by
    intro z hz
    obtain ⟨hs,hv⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hsl,hss⟩ := mem_bandPatterns.mp hs
    obtain ⟨hvm,hvi⟩ := mem_injTuples.mp hv
    exact ⟨fun i => ⟨hsl i,hvm i⟩,hvi⟩
  have hmaps : ∀ z∈T, supp z ∈ E := by
    intro z hz
    obtain ⟨hs,hv⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hm,hi⟩ := ht z hz
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powersetCard.mpr
      constructor
      · intro p hp
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact hsub _ (hm i).1 (hm i).2
      · dsimp [supp]
        rw [Finset.card_image_of_injective _ hi]
        simp
    · dsimp [supp]
      rw [Finset.prod_image hi.injOn]
      exact hprod z.1 hs z.2 hv
  have hfiber : ∀ W∈E, (T.filter (fun z => supp z=W)).card≤d.factorial := by
    intro W hW
    let Tf := T.filter (fun z => supp z=W)
    have hcard : W.card=d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2
    let f0 (z : Tf) (i : Fin d) : W := ⟨z.val.2 i, by
      have H := (Finset.mem_filter.mp z.property).2
      rw [← H]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hbij (z:Tf) : Function.Bijective (f0 z) := by
      constructor
      · intro i j H
        exact (ht z.val (Finset.mem_filter.mp z.property).1).2 (congrArg Subtype.val H)
      · intro p
        have H := (Finset.mem_filter.mp z.property).2
        have hp : p.val ∈ supp z.val := H.symm ▸ p.property
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
        exact ⟨i,Subtype.ext hi⟩
    let g : Tf → (Fin d ≃ W) := fun z => Equiv.ofBijective (f0 z) (hbij z)
    have hg : Function.Injective g := by
      intro z v H
      have h2 : z.val.2=v.val.2 := by
        funext i
        exact congrArg Subtype.val (congrFun (congrArg Equiv.toFun H) i)
      have hz := (ht z.val (Finset.mem_filter.mp z.property).1).1
      have hv := (ht v.val (Finset.mem_filter.mp v.property).1).1
      have h1 : z.val.1=v.val.1 := by
        funext i
        by_contra hne
        have hp := (hz i).2
        have hq := (hv i).2
        rw [← h2] at hq
        exact Finset.disjoint_left.mp (hdisj _ (hz i).1 _ (hv i).1 hne) hp hq
      exact Subtype.ext (Sigma.ext h1 (heq_of_eq h2))
    have He : Fintype.card (Fin d)=Fintype.card W := by simp [hcard]
    have H := Fintype.card_le_of_injective g hg
    rw [Fintype.card_equiv (Fintype.equivOfCardEq He),Fintype.card_fin,Fintype.card_coe] at H
    exact H
  have hu := Finset.card_le_mul_card_image_of_maps_to hmaps d.factorial hfiber
  have hl : (F.card:ℝ)*K^d*(2:ℝ)^σ ≤ (T.card:ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      _ = ∑ s∈F, K^d*(2:ℝ)^σ := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun s hs => ?_)
    have h := mem_bandPatterns.mp hs
    have H : K^d*(2:ℝ)^σ ≤ ∏ i, (((B (s i)).card-d:ℕ):ℝ) := by
      have heq : K^d*(2:ℝ)^σ = ∏ i : Fin d, K*(2:ℝ)^s i := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,h.2,Finset.prod_const]
        simp
      rw [heq]
      apply Finset.prod_le_prod₀
      · intro i hi; positivity
      · intro i hi; exact hsize _ (h.1 i)
    exact H.trans (by exact_mod_cast injTuples_card_lower (fun i => B (s i)))
  exact hl.trans (by exact_mod_cast hu)

end Erdos983Intermediate.Critical
