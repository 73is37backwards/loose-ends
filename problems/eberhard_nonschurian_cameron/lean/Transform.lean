module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true

open scoped BigOperators
namespace Cameron

/-- The simultaneous, coordinatewise action of an alphabet matrix on word functions. -/
noncomputable def wordTransform {α ι R : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [CommRing R]
    (M : Matrix α α R) (u : (ι → α) → R) (x : ι → α) : R :=
  ∑ y : ι → α, (∏ i, M (x i) (y i)) * u y

/-- Columns of this matrix are one-hot encodings of the letters. -/
noncomputable def selector {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (x : α → α) : Matrix α α R := by
  classical
  exact fun i j => if x j = i then 1 else 0

noncomputable def alternating {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (x : α → α) : R := by
  classical
  exact (selector (R := R) x).det

private theorem selector_apply {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (x : α → α) (i j : α) : (selector (R := R) x) i j = if x j = i then 1 else 0 := by
  classical
  unfold selector
  split_ifs <;> rfl

/-- Expanding the alternating tensor as the signed sum of permutation words. -/
theorem alternating_expansion {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R] (x : α → α) :
    alternating (R := R) x = ∑ σ : Equiv.Perm α,
      if x = (σ : α → α) then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
  classical
  unfold alternating
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : x = (σ : α → α)
  · subst x
    simp [selector_apply]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ σ i := Function.ne_iff.mp h
    have hz : (∏ j, (selector (R := R) x) (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [selector_apply, hi]
    simp [hz]

/-- A nonpermutation word has zero alternating coefficient. -/
theorem alternating_not_bijective {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (x : α → α) (hx : ¬ Function.Bijective x) : alternating (R := R) x = 0 := by
  classical
  rw [alternating_expansion]
  apply Finset.sum_eq_zero
  intro σ _
  have h : x ≠ (σ : α → α) := by
    intro heq
    exact hx (heq.symm ▸ σ.bijective)
  simp [h]

/-- The alternating coefficient at a permutation word is its sign. -/
theorem alternating_perm {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (σ : Equiv.Perm α) : alternating (R := R) (σ : α → α) = ((Equiv.Perm.sign σ : ℤ) : R) := by
  classical
  rw [alternating_expansion]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    have h : (σ : α → α) ≠ (τ : α → α) := by
      intro heq
      exact hτ (Equiv.coe_fn_injective heq.symm)
    simp [h]
  · simp

/-- The alternating tensor transforms under the determinant character, over
any commutative ring and with no invertibility assumption on M. -/
theorem wordTransform_alternating {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (x : α → α) :
    wordTransform M alternating x = M.det * alternating x := by
  classical
  have heq : M.transpose * selector (R := R) x = fun i j => M (x j) i := by
    ext i j
    simp [Matrix.mul_apply, selector_apply, mul_ite, Matrix.transpose_apply]
  calc
    wordTransform M alternating x = ∑ σ : Equiv.Perm α,
        (∏ i, M (x i) (σ i)) * ((Equiv.Perm.sign σ : ℤ) : R) := by
      unfold wordTransform
      simp_rw [alternating_expansion, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = (M.transpose * selector (R := R) x).det := by
      rw [heq, Matrix.det_apply' (fun i j => M (x j) i)]
      apply Finset.sum_congr rfl
      intro σ _
      simp [mul_comm]
    _ = M.det * alternating x := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      rfl

/-- Four independent alternating blocks, interpreted as a function on words
indexed by `(Fin 4 × α)`. -/
noncomputable def fourAlt {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (x : Fin 4 × α → α) : R := ∏ b : Fin 4, alternating (R := R) (fun i => x (b,i))

/-- The four-block sign tensor transforms under the fourth power of the
determinant character. -/
theorem wordTransform_fourAlt {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (x : Fin 4 × α → α) :
    wordTransform M fourAlt x = M.det ^ 4 * fourAlt x := by
  classical
  let E : (Fin 4 → α → α) ≃ (Fin 4 × α → α) := (Equiv.curry (Fin 4) α α).symm
  calc
    wordTransform M fourAlt x = ∑ y : Fin 4 → α → α,
        (∏ i : Fin 4 × α, M (x i) ((E y) i)) * fourAlt (E y) := by
      unfold wordTransform
      symm
      apply Fintype.sum_equiv E _ _
      intro y
      rfl
    _ = ∏ b : Fin 4, wordTransform M alternating (fun i => x (b,i)) := by
      simp only [E, Equiv.curry_symm_apply, fourAlt, Fintype.prod_prod_type]
      simp_rw [← Finset.prod_mul_distrib]
      change (∑ y : Fin 4 → α → α, ∏ b : Fin 4, (∏ i : α, M (x (b,i)) (y b i)) * alternating (y b)) = _
      symm
      unfold wordTransform
      exact Fintype.prod_sum (fun (b : Fin 4) (v : α → α) => (∏ i : α, M (x (b,i)) (v i)) * alternating v)
    _ = M.det ^ 4 * fourAlt x := by
      simp_rw [wordTransform_alternating, Finset.prod_mul_distrib]
      simp [fourAlt]

end Cameron
