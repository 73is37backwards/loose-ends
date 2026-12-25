module

public import problems.eberhard_nonschurian_cameron.lean.Transform

@[expose] public section

set_option warningAsError true

open scoped BigOperators
namespace Cameron
variable {α ι R : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [CommRing R]

/-- Intersection coefficients for the tensor power of a base with coefficients p. -/
noncomputable def tensorConv (p : α → α → α → R) (u v : (ι → α) → R) (x : ι → α) : R :=
  ∑ a : ι → α, ∑ b : ι → α, (∏ i, p (a i) (b i) (x i)) * u a * v b

/-- Composition of simultaneous alphabet transforms really is matrix multiplication. -/
theorem wordTransform_mul (M N : Matrix α α R) (u : (ι → α) → R) (x : ι → α) :
    wordTransform (M * N) u x = wordTransform M (wordTransform N u) x := by
  classical
  unfold wordTransform
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The identity alphabet transform on tensor words. -/
theorem wordTransform_id (u : (ι → α) → R) (x : ι → α) :
    wordTransform (1 : Matrix α α R) u x = u x := by
  classical
  unfold wordTransform
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
    have hz : (∏ j, (1 : Matrix α α R) (x j) (y j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Ne.symm hi]
    simp [hz]
  · simp

/-- If the supplied rows are base characters, their products diagonalize the actual
tensor intersection coefficients, not only a postulated transported multiplication. -/
theorem transform_tensorConv (p : α → α → α → R) (M : Matrix α α R)
    (hM : ∀ i a b, (∑ j, M i j * p a b j) = M i a * M i b)
    (u v : (ι → α) → R) (x : ι → α) :
    wordTransform M (tensorConv p u v) x = wordTransform M u x * wordTransform M v x := by
  classical
  have factor (a b : ι → α) :
      (∑ y : ι → α, ∏ i, M (x i) (y i) * p (a i) (b i) (y i)) =
      (∏ i, M (x i) (a i)) * ∏ i, M (x i) (b i) := by
    calc
      _ = ∏ i, ∑ j : α, M (x i) j * p (a i) (b i) j :=
        (Fintype.prod_sum (fun (i : ι) (j : α) => M (x i) j * p (a i) (b i) j)).symm
      _ = _ := by simp_rw [hM, Finset.prod_mul_distrib]
  unfold wordTransform tensorConv
  calc
    _ = ∑ a : ι → α, ∑ b : ι → α,
          (∑ y : ι → α, ∏ i, M (x i) (y i) * p (a i) (b i) (y i)) * u a * v b := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            apply Finset.sum_congr rfl
            intro y _
            ring
    _ = _ := by
      simp_rw [factor]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Cell-constancy, without identifying distinct labels that parameterize the cells. -/
def CellConstant {W S : Type*} (P : W → S) (u : W → R) : Prop :=
  ∀ x y, P x = P y → u x = u y

/-- The forward implication needed by the construction: base character identities,
an inverse eigenmatrix, and invariant cells force all tensor fusion coefficients to
be constant. The conclusion below uses the original (untransformed) coefficients. -/
theorem tensorConv_cellConstant {S : Type*} (P : (ι → α) → S)
    (p : α → α → α → R) (M N : Matrix α α R) (inv : N * M = 1)
    (hM : ∀ i a b, (∑ j, M i j * p a b j) = M i a * M i b)
    (stableM : ∀ u, CellConstant P u → CellConstant P (wordTransform M u))
    (stableN : ∀ u, CellConstant P u → CellConstant P (wordTransform N u))
    (u v : (ι → α) → R) (hu : CellConstant P u) (hv : CellConstant P v) :
    CellConstant P (tensorConv p u v) := by
  let w := tensorConv p u v
  have hw : CellConstant P (wordTransform M w) := by
    intro x y heq
    simpa only [w, transform_tensorConv p M hM] using
      congrArg₂ (· * ·) (stableM _ hu x y heq) (stableM _ hv x y heq)
  have hc := stableN _ hw
  change CellConstant P w
  have eq : wordTransform N (wordTransform M w) = w := by
    funext x
    rw [← wordTransform_mul, inv, wordTransform_id]
  exact eq ▸ hc

/-- A direct intersection-number statement for any two cells and any two
equivalent output words. No coherence conclusion is a hypothesis. -/
theorem fusion_count_eq {S : Type*} [DecidableEq S] (P : (ι → α) → S)
    (p : α → α → α → R) (M N : Matrix α α R) (inv : N * M = 1)
    (hM : ∀ i a b, (∑ j, M i j * p a b j) = M i a * M i b)
    (stableM : ∀ u, CellConstant P u → CellConstant P (wordTransform M u))
    (stableN : ∀ u, CellConstant P u → CellConstant P (wordTransform N u))
    (A B : S) (x y : ι → α) (hxy : P x = P y) :
    (∑ a : ι → α, ∑ b : ι → α, (∏ i, p (a i) (b i) (x i)) *
      (if P a = A then 1 else 0) * (if P b = B then 1 else 0)) =
    (∑ a : ι → α, ∑ b : ι → α, (∏ i, p (a i) (b i) (y i)) *
      (if P a = A then 1 else 0) * (if P b = B then 1 else 0)) := by
  apply tensorConv_cellConstant P p M N inv hM stableM stableN
      (fun a => if P a = A then 1 else 0) (fun b => if P b = B then 1 else 0) _ _ x y hxy
  all_goals intro a b h; simp only [h]

end Cameron

