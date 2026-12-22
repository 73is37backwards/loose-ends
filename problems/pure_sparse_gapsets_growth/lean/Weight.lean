module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section


open Finset
namespace GapsetGrowth

def pairWeight (x : ℝ) (s : Fin 3) : ℝ :=
  if s = 2 then x*x else x
def pairTotal (x : ℝ) : ℝ := 2*x+x*x
theorem pairWeight_sum (x : ℝ) : ∑ s : Fin 3, pairWeight x s = pairTotal x := by
  rw [Fin.sum_univ_three]
  simp [pairWeight,pairTotal]
  ring

theorem pairWeight_nonneg (x : ℝ) (hx : 0 ≤ x) (s : Fin 3) :
    0 ≤ pairWeight x s := by unfold pairWeight; split <;> positivity

def allowedPairWeight (x : ℝ) (f g : Fin 3) (p : Fin 3 × Fin 3) : ℝ :=
  if p = (f,g) then 0 else pairWeight x p.1 * pairWeight x p.2

theorem allowedPairWeight_sum (x : ℝ) (f g : Fin 3) (hf : f ≠ 2) (hg : g ≠ 2) :
    ∑ p : Fin 3 × Fin 3, allowedPairWeight x f g p = pairTotal x ^ 2 - x^2 := by
  have hh : ∑ p : Fin 3 × Fin 3, pairWeight x p.1 * pairWeight x p.2 = pairTotal x ^ 2 := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum]
    simp only [pairWeight_sum,pow_two]
  have hw : pairWeight x f * pairWeight x g = x^2 := by simp [pairWeight,hf,hg,pow_two]
  let F : Fin 3 × Fin 3 → ℝ := fun p => pairWeight x p.1 * pairWeight x p.2
  have hsum : ∑ p : Fin 3 × Fin 3, allowedPairWeight x f g p =
      ∑ p ∈ (univ : Finset (Fin 3 × Fin 3)).erase (f,g), F p := by
    rw [← sum_erase_add _ _ (mem_univ (f,g))]
    have hz : allowedPairWeight x f g (f,g) = 0 := by simp [allowedPairWeight]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro p hp
    simp [F, allowedPairWeight, (mem_erase.mp hp).1]
  rw [hsum]
  have h := sum_erase_add ((univ : Finset (Fin 3 × Fin 3))) F (mem_univ (f,g))
  change (∑ p ∈ (univ : Finset (Fin 3 × Fin 3)).erase (f,g), F p) + pairWeight x f * pairWeight x g = _ at h
  rw [hw] at h
  change _ = _ at hh
  have hF : ∑ p, F p = pairTotal x ^ 2 := hh
  rw [hF] at h
  linarith

theorem sum_all_functions {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β → ℝ) :
    (∑ g : α → β, ∏ i, f i (g i)) = ∏ i, ∑ j, f i j := by
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (univ : Finset β) f)

/-- A family of forbidden joint states on disjoint pairs of coordinates removes exactly
one of nine local weighted states for each pair. The arbitrary injection allocates
two distinct blocks to each edge and ensures independence. -/
theorem sum_matching_weight {B E : Type*} [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] (x : ℝ)
    (j : E × Bool → B) (hj : Function.Injective j)
    (bad : E → Bool → Fin 3) (hbad : ∀ i b, bad i b ≠ 2) :
    (∑ f : B → Fin 3,
      if (∀ i : E, ¬ (f (j (i,false)) = bad i false ∧ f (j (i,true)) = bad i true))
      then ∏ z, pairWeight x (f z) else 0) =
      (pairTotal x ^ 2 - x^2) ^ Fintype.card E *
        pairTotal x ^ (Fintype.card B - 2*Fintype.card E) := by
  classical
  let D := { b : B // b ∉ Set.range j }
  let e : (E × Bool) ⊕ D ≃ B :=
    (Equiv.sumCongr (Equiv.ofInjective j hj) (Equiv.refl D)).trans (Equiv.Set.sumCompl (Set.range j))
  have he : ∀ i, e (Sum.inl i) = j i := by intro i; rfl
  let c : ((E × Bool) → Fin 3) ≃ (E → Fin 3 × Fin 3) :=
    (Equiv.curry E Bool (Fin 3)).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd (Fin 3))
  let p : (B → Fin 3) ≃ (E → Fin 3 × Fin 3) × (D → Fin 3) :=
    (e.symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr c (Equiv.refl _)))
  have hp₁ : ∀ (f : B → Fin 3) i, ((p f).1 i).1 = f (j (i,false)) := by intro f i; rfl
  have hp₂ : ∀ (f : B → Fin 3) i, ((p f).1 i).2 = f (j (i,true)) := by intro f i; rfl
  have hp₃ : ∀ (f : B → Fin 3) (i : D), (p f).2 i = f (e (Sum.inr i)) := by intro f i; rfl
  have hsplit : ∀ f : B → Fin 3,
      (∏ z, pairWeight x (f z)) =
      (∏ i : E, pairWeight x (((p f).1 i).1) * pairWeight x (((p f).1 i).2)) *
        ∏ z : D, pairWeight x ((p f).2 z) := by
    intro f
    rw [Fintype.prod_equiv e.symm (fun z => pairWeight x (f z))
      (fun z => pairWeight x (f (e z))) (by intro z; simp)]
    rw [Fintype.prod_sum_type]
    congr 1
    · rw [Fintype.prod_prod_type]
      apply prod_congr rfl
      intro i hi
      rw [Fintype.prod_bool, hp₁, hp₂, he, he, mul_comm]
  calc
    _ = ∑ q : (E → Fin 3 × Fin 3) × (D → Fin 3),
        (∏ i, allowedPairWeight x (bad i false) (bad i true) (q.1 i)) *
          ∏ z, pairWeight x (q.2 z) := by
      apply Fintype.sum_equiv p
      intro f
      split_ifs with h
      · rw [hsplit]
        congr 1
        apply prod_congr rfl
        intro i hi
        unfold allowedPairWeight
        rw [ite_eq_right]
        intro hp
        exact h i ⟨by simpa [hp₁] using congrArg Prod.fst hp,
          by simpa [hp₂] using congrArg Prod.snd hp⟩
      · symm
        push Not at h
        obtain ⟨i,hi₁,hi₂⟩ := h
        have hprod : (∏ i, allowedPairWeight x (bad i false) (bad i true) ((p f).1 i)) = 0 := by
          apply prod_eq_zero (mem_univ i)
          unfold allowedPairWeight
          rw [ite_eq_left (Prod.ext (by rw [hp₁,hi₁]) (by rw [hp₂,hi₂]))]
        rw [hprod,zero_mul]
    _ = (∑ q : E → Fin 3 × Fin 3, ∏ i, allowedPairWeight x (bad i false) (bad i true) (q i)) *
        (∑ q : D → Fin 3, ∏ z, pairWeight x (q z)) := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← sum_mul_sum]
    _ = (pairTotal x ^ 2 - x^2) ^ Fintype.card E *
        pairTotal x ^ (Fintype.card B - 2*Fintype.card E) := by
      rw [sum_all_functions, sum_all_functions]
      simp_rw [allowedPairWeight_sum x _ _ (hbad _ _) (hbad _ _), pairWeight_sum]
      rw [prod_const, prod_const]
      simp only [card_univ]
      have hCard := Fintype.card_congr e
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at hCard
      congr 2
      omega

#print axioms sum_matching_weight
end GapsetGrowth
