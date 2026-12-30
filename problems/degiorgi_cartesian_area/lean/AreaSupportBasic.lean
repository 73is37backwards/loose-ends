module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic

@[expose] public section

namespace DeGiorgiCartesian

open scoped Matrix BigOperators

/-- The derivative of a map from `ℝⁿ` to `ℝᵏ`, with the Frobenius Euclidean structure. -/
abbrev AreaMat (n k : ℕ) := EuclideanSpace ℝ (Fin k × Fin n)

/-- Matrix coordinates of the Euclidean derivative carrier. -/
def areaMatrix {n k : ℕ} (A : AreaMat n k) : Matrix (Fin k) (Fin n) ℝ :=
  fun i j => A (i,j)

/-- The inverse coordinate transport. -/
def areaFromMatrix {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) : AreaMat n k :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

@[simp] theorem areaMatrix_fromMatrix {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    areaMatrix (areaFromMatrix A) = A := by
  ext i j
  rfl

@[simp] theorem areaFromMatrix_matrix {n k : ℕ} (A : AreaMat n k) :
    areaFromMatrix (areaMatrix A) = A := by
  ext ⟨i,j⟩
  rfl

/-- De Giorgi's actual Cartesian area density. -/
noncomputable def cartesianArea {n k : ℕ} (A : AreaMat n k) : ℝ :=
  Real.sqrt (Matrix.det (1 + (areaMatrix A)ᵀ * areaMatrix A))

/-- Bi-orthogonal invariance of a matrix density. -/
def AreaInvariant {n k : ℕ} (H : AreaMat n k → ℝ) : Prop :=
  ∀ (A : AreaMat n k) (L : Matrix (Fin k) (Fin k) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
    Lᵀ * L = 1 → R * Rᵀ = 1 → H (areaFromMatrix (L * areaMatrix A * R)) = H A

@[simp] theorem cartesianArea_zero {n k : ℕ} : cartesianArea (0 : AreaMat n k) = 1 := by
  have h : areaMatrix (0 : AreaMat n k) = 0 := by ext i j; rfl
  simp [cartesianArea, h]

/-- Exact Frobenius squared norm, in matrix coordinates. -/
theorem areaNorm_sq {n k : ℕ} (A : AreaMat n k) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (areaMatrix A i j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rw [Fintype.sum_prod_type]
  simp [areaMatrix, Real.norm_eq_abs]

end DeGiorgiCartesian
