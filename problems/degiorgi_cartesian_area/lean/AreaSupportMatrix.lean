module

public import problems.degiorgi_cartesian_area.lean.AreaSupportBasic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

namespace DeGiorgiCartesian

open Matrix Unitary
open scoped Matrix BigOperators ComplexOrder

private theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ => hf i
    calc
      1 + (f a + ∑ i ∈ s, f i) ≤ (1 + f a) * (1 + ∑ i ∈ s, f i) := by
        nlinarith [mul_nonneg (hf a) hs]
      _ ≤ (1 + f a) * ∏ i ∈ s, (1 + f i) := by
        exact mul_le_mul_of_nonneg_left ih (by linarith [hf a])

/-- Determinant lower bound for a positive semidefinite matrix, without Cauchy–Binet. -/
theorem det_one_add_ge_one_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.PosSemidef) : 1 + M.trace ≤ (1+M).det := by
  let h := hM.isHermitian
  let U := h.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star U)
  have hdiag : E M = diagonal h.eigenvalues := by
    simpa [E,U,RCLike.ofReal_real_eq_id] using h.conjStarAlgAut_star_eigenvectorUnitary
  have hone : E (1+M) = diagonal (fun i => 1+h.eigenvalues i) := by
    rw [map_add, map_one, hdiag, ← Matrix.diagonal_one, Matrix.diagonal_add]
  have hdet : (E (1+M)).det = (1+M).det := by
    change (conjStarAlgAut ℝ (Matrix ι ι ℝ) (star U) (1+M)).det = _
    rw [conjStarAlgAut_star_apply, det_mul, det_mul]
    have hu : (star (U : Matrix ι ι ℝ)).det * (U : Matrix ι ι ℝ).det = 1 := by
      rw [← det_mul, Unitary.coe_star_mul_self, det_one]
    calc
      (star (U : Matrix ι ι ℝ)).det * (1+M).det * (U : Matrix ι ι ℝ).det =
          ((star (U : Matrix ι ι ℝ)).det * (U : Matrix ι ι ℝ).det) * (1+M).det := by ring
      _ = _ := by rw [hu, one_mul]
  have htrace : M.trace = ∑ i, h.eigenvalues i := by
    simpa [RCLike.ofReal_real_eq_id] using h.trace_eq_sum_eigenvalues
  rw [htrace, ← hdet, hone, det_diagonal]
  exact one_add_sum_le_prod Finset.univ h.eigenvalues (fun i => hM.eigenvalues_nonneg i)

/-- The trace of the Gram matrix is exactly the squared Euclidean norm. -/
theorem areaGram_trace {n k : ℕ} (A : AreaMat n k) :
    ((areaMatrix A)ᵀ * areaMatrix A).trace = ‖A‖ ^ 2 := by
  rw [areaNorm_sq, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply, pow_two]

/-- Global lower bound for the Cartesian area integrand. -/
theorem cartesianArea_lower {n k : ℕ} (A : AreaMat n k) :
    Real.sqrt (1 + ‖A‖ ^ 2) ≤ cartesianArea A := by
  have hPSD : ((areaMatrix A)ᵀ * areaMatrix A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (areaMatrix A)
  unfold cartesianArea
  apply Real.sqrt_le_sqrt
  rw [← areaGram_trace]
  exact det_one_add_ge_one_trace _ hPSD

/-- Matrix multiplication leaves the area unchanged under both orthogonal actions. -/
theorem cartesianArea_invariant {n k : ℕ} : AreaInvariant (@cartesianArea n k) := by
  intro A L R hL hR
  rw [cartesianArea, cartesianArea, areaMatrix_fromMatrix]
  congr 1
  have hg : (L * areaMatrix A * R)ᵀ * (L * areaMatrix A * R) =
      Rᵀ * ((areaMatrix A)ᵀ * areaMatrix A * R) := by
    simp only [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L, hL, Matrix.one_mul]
  rw [hg, Matrix.det_one_add_mul_comm]
  simp only [Matrix.mul_assoc, hR, Matrix.mul_one]

/-- Same exact invariance for the Frobenius norm. -/
theorem areaNorm_invariant {n k : ℕ} : AreaInvariant (fun A : AreaMat n k => ‖A‖) := by
  intro A L R hL hR
  have hs : ‖areaFromMatrix (L * areaMatrix A * R)‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← areaGram_trace, ← areaGram_trace, areaMatrix_fromMatrix]
    have hg : (L * areaMatrix A * R)ᵀ * (L * areaMatrix A * R) =
        Rᵀ * ((areaMatrix A)ᵀ * areaMatrix A * R) := by
      simp only [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Lᵀ L, hL, Matrix.one_mul]
    rw [hg, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  nlinarith [norm_nonneg A, norm_nonneg (areaFromMatrix (L * areaMatrix A * R))]

/-- Expansion of `det (1+M)` over all principal minors, using only determinant multilinearity. -/
theorem det_one_add_sum_principal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (1+M).det = ∑ t : Finset ι, (M.submatrix (Subtype.val : t → ι) Subtype.val).det := by
  classical
  rw [add_comm]
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  calc
    (M + 1).det = D (M.row + (1 : Matrix ι ι ℝ).row) := rfl
    _ = ∑ t : Finset ι, D (t.piecewise M.row (1 : Matrix ι ι ℝ).row) :=
      D.map_add_univ _ _
    _ = _ := Finset.sum_congr rfl fun t _ => Matrix.det_piecewise_one_eq_submatrix_det M t

/-- The squared minor indexed by matching row and column subsets in increasing order. -/
noncomputable def minorSq {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (s : Finset (Fin k)) (t : Finset (Fin n)) : ℝ :=
  if h : s.card = t.card then
    (A.submatrix (s.orderEmbOfFin h) (t.orderEmbOfFin rfl)).det ^ 2
  else 0

/-- Ordinary rectangular Cauchy–Binet for the Gram matrix of a column submatrix.
This classical algebra fact is stated explicitly where needed, rather than a new axiom. -/
def GramCauchyBinet (n k : ℕ) : Prop :=
  ∀ (A : Matrix (Fin k) (Fin n) ℝ) (t : Finset (Fin n)),
    ((Aᵀ*A).submatrix (Subtype.val : t → Fin n) Subtype.val).det =
      ∑ s ∈ Finset.univ.powersetCard t.card, minorSq A s t

/-- De Giorgi's literal density: one plus the squares of all positive-order minors. -/
noncomputable def literalArea {n k : ℕ} (A : AreaMat n k) : ℝ :=
  Real.sqrt (1 + ∑ t ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
    ∑ s ∈ Finset.univ.powersetCard t.card, minorSq (areaMatrix A) s t)

/-- Exact equivalence between the literal 1992 density and Cartesian area,
conditional only on ordinary rectangular Cauchy–Binet. -/
theorem literalArea_eq_cartesianArea {n k : ℕ} (hCB : GramCauchyBinet n k)
    (A : AreaMat n k) : literalArea A = cartesianArea A := by
  unfold literalArea cartesianArea
  congr 1
  rw [det_one_add_sum_principal]
  unfold GramCauchyBinet at hCB
  simp_rw [hCB]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  simp [minorSq]

end DeGiorgiCartesian
