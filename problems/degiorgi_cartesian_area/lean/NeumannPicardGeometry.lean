module

public import problems.degiorgi_cartesian_area.lean.VariationalBasic
public import problems.degiorgi_cartesian_area.lean.NeumannPicardAlgebra

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

/-- Matrix times a vector, with rows indexed by target coordinates. -/
noncomputable def matVec {n k : ℕ} (A : AreaMat n k) (v : DomainPoint n) :
    TargetPoint k := WithLp.toLp 2 (fun i => ∑ j, A (i,j) * v j)

/-- Homogeneous normal trace on the sphere; the unnormalised normal is `x-c`. -/
def normalZero {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (P : DomainPoint n → AreaMat n k) : Prop :=
  ∀ x, dist x c = R → matVec (P x) (x-c) = 0

/-- A slice of a Hessian in one domain direction. -/
noncomputable def hessSlice {n k : ℕ} (H : HessMat n k) (j : Fin n) : AreaMat n k :=
  WithLp.toLp 2 (fun p => H (p.1,p.2,j))

/-- The selected column of a matrix. -/
noncomputable def matColumn {n k : ℕ} (A : AreaMat n k) (j : Fin n) : TargetPoint k :=
  WithLp.toLp 2 (fun i => A (i,j))

theorem norm_hessSlice_le {n k : ℕ} (H : HessMat n k) (j : Fin n) :
    ‖hessSlice H j‖ ≤ ‖H‖ := by
  have hh : ‖hessSlice H j‖ ^ 2 ≤ ‖H‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hessSlice, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_le_sum
    intro i hi
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro l hl
    exact Finset.single_le_sum (f := fun t : Fin n => H (i,l,t) ^ 2)
      (fun a ha => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (hessSlice H j), norm_nonneg H]

theorem norm_matColumn_le {n k : ℕ} (A : AreaMat n k) (j : Fin n) :
    ‖matColumn A j‖ ≤ ‖A‖ := by
  have hh : ‖matColumn A j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [matColumn, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (f := fun t : Fin n => A (i,t) ^ 2)
      (fun a ha => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (matColumn A j), norm_nonneg A]

/-- Divergence of the weak derivative of a matrix field, including the Laplacian
when the matrix field is a gradient. -/
noncomputable def tensorTrace {n k : ℕ} (H : HessMat n k) : TargetPoint k :=
  ∑ j, matColumn (hessSlice H j) j

@[simp] theorem tensorTrace_apply {n k : ℕ} (H : HessMat n k) (i : Fin k) :
    tensorTrace H i = ∑ j, H (i,j,j) := by
  change (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) i) (∑ j, matColumn (hessSlice H j) j) = _
  rw [map_sum]
  rfl

/-- The chain-rule derivative tensor for a composition with a matrix field. -/
noncomputable def chainTensor {n k : ℕ} (B : AreaMat n k → AreaMat n k)
    (A : AreaMat n k) (H : HessMat n k) : HessMat n k :=
  WithLp.toLp 2 (fun p => (fderiv ℝ B A (hessSlice H p.2.2)) (p.1,p.2.1))

@[simp] theorem hessSlice_chainTensor {n k : ℕ} (B : AreaMat n k → AreaMat n k)
    (A : AreaMat n k) (H : HessMat n k) (j : Fin n) :
    hessSlice (chainTensor B A H) j = fderiv ℝ B A (hessSlice H j) := by
  ext ⟨i,l⟩
  rfl

/-- Pointwise divergence bound obtained by contracting the genuine chain-rule
tensor. The harmless factor `n` is used instead of the sharper `√n`. -/
theorem norm_trace_chain_le {n k : ℕ} {B : AreaMat n k → AreaMat n k}
    {η : ℝ} (hη : 0 ≤ η) (hB : ∀ A, ‖fderiv ℝ B A‖ ≤ η)
    (A : AreaMat n k) (H : HessMat n k) :
    ‖tensorTrace (chainTensor B A H)‖ ≤ (n:ℝ) * η * ‖H‖ := by
  unfold tensorTrace
  calc
    ‖∑ j, matColumn (hessSlice (chainTensor B A H) j) j‖
        ≤ ∑ j, ‖matColumn (hessSlice (chainTensor B A H) j) j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin n, η * ‖H‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hessSlice_chainTensor]
      calc
        ‖matColumn (fderiv ℝ B A (hessSlice H j)) j‖ ≤
            ‖fderiv ℝ B A (hessSlice H j)‖ := norm_matColumn_le _ _
        _ ≤ ‖fderiv ℝ B A‖ * ‖hessSlice H j‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * ‖H‖ := mul_le_mul (hB A) (norm_hessSlice_le _ _) (norm_nonneg _) hη
    _ = _ := by simp [mul_assoc]

end DeGiorgiCartesian
