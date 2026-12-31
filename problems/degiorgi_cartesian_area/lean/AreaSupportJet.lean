module

public import problems.degiorgi_cartesian_area.lean.AreaSupportTangent
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace DeGiorgiCartesian

open Matrix Polynomial
open scoped Matrix BigOperators ComplexOrder

/-- The positive radicand of the Cartesian area. -/
noncomputable def areaRadicand {n k : ℕ} (A : AreaMat n k) : ℝ :=
  Matrix.det (1 + (areaMatrix A)ᵀ * areaMatrix A)

theorem areaRadicand_ge_one {n k : ℕ} (A : AreaMat n k) : 1 + ‖A‖^2 ≤ areaRadicand A := by
  have hPSD : ((areaMatrix A)ᵀ * areaMatrix A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (areaMatrix A)
  rw [← areaGram_trace]
  exact det_one_add_ge_one_trace _ hPSD

theorem areaRadicand_pos {n k : ℕ} (A : AreaMat n k) : 0 < areaRadicand A := by
  linarith [areaRadicand_ge_one A, sq_nonneg ‖A‖]

/-- Finite polynomial coordinate expansion gives smoothness of the area radicand. -/
theorem areaRadicand_smooth {n k : ℕ} : ContDiff ℝ ⊤ (@areaRadicand n k) := by
  have hentry (i : Fin k) (j : Fin n) :
      ContDiff ℝ ⊤ (fun A : AreaMat n k => areaMatrix A i j) := by
    exact contDiff_piLp_apply 2
  unfold areaRadicand
  simp only [Matrix.det_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Units.smul_def, zsmul_eq_mul]
  fun_prop

/-- Cartesian area is smooth everywhere. -/
theorem cartesianArea_smooth {n k : ℕ} : ContDiff ℝ ⊤ (@cartesianArea n k) :=
  areaRadicand_smooth.sqrt (fun A => (areaRadicand_pos A).ne')

@[simp] theorem areaMatrix_smul {n k : ℕ} (t : ℝ) (A : AreaMat n k) :
    areaMatrix (t • A) = t • areaMatrix A := by
  ext i j
  rfl

/-- The polynomial in `r` recording `det (1+r AᵀA)`. -/
noncomputable def gramPolynomial {n k : ℕ} (A : AreaMat n k) : ℝ[X] :=
  Matrix.det (1 + (X : ℝ[X]) • ((areaMatrix A)ᵀ * areaMatrix A).map C)

theorem gramPolynomial_eval_zero {n k : ℕ} (A : AreaMat n k) : (gramPolynomial A).eval 0 = 1 := by
  rw [gramPolynomial, eval_det_add_X_smul]
  simp

theorem gramPolynomial_derivative_zero {n k : ℕ} (A : AreaMat n k) :
    (gramPolynomial A).derivative.eval 0 = ‖A‖^2 := by
  rw [gramPolynomial, Matrix.derivative_det_one_add_X_smul, areaGram_trace]

/-- Exact one-dimensional restriction, not an asymptotic expansion. -/
theorem areaRadicand_smul {n k : ℕ} (A : AreaMat n k) (t : ℝ) :
    areaRadicand (t • A) = (gramPolynomial A).eval (t^2) := by
  unfold areaRadicand gramPolynomial
  rw [areaMatrix_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change _ = (Polynomial.evalRingHom (t^2)) (Matrix.det _)
  rw [RingHom.map_det, pow_two]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Polynomial.evalRingHom]
  split_ifs <;> simp <;> left <;> simp [Matrix.mul_apply, Polynomial.eval_finsetSum]

/-- The factor left after differentiating the even area restriction on a line. -/
noncomputable def rayFactor {n k : ℕ} (A : AreaMat n k) (t : ℝ) : ℝ :=
  (gramPolynomial A).derivative.eval (t^2) / Real.sqrt ((gramPolynomial A).eval (t^2))

@[simp] theorem rayFactor_zero {n k : ℕ} (A : AreaMat n k) : rayFactor A 0 = ‖A‖^2 := by
  simp [rayFactor, gramPolynomial_derivative_zero, gramPolynomial_eval_zero]

private theorem polynomial_comp_sq_hasDeriv (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.eval (s^2)) (p.derivative.eval (t^2)*(2*t)) t := by
  convert (p.hasDerivAt (t^2)).comp t ((hasDerivAt_id t).pow 2) using 1 <;> first | rfl | simp

private theorem gram_eval_sq_pos {n k : ℕ} (A : AreaMat n k) (t : ℝ) :
    0 < (gramPolynomial A).eval (t^2) := by
  rw [← areaRadicand_smul]
  exact areaRadicand_pos _

/-- The area restriction to a line has exact derivative `t` times a smooth factor. -/
theorem areaRay_hasDeriv {n k : ℕ} (A : AreaMat n k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cartesianArea (s • A)) (t * rayFactor A t) t := by
  have hd := (polynomial_comp_sq_hasDeriv (gramPolynomial A) t).sqrt (gram_eval_sq_pos A t).ne'
  have hpos := Real.sqrt_pos.2 (gram_eval_sq_pos A t)
  convert hd using 1
  · ext s
    exact congrArg Real.sqrt (areaRadicand_smul A s)
  · unfold rayFactor
    field_simp

/-- The derivative of the area restriction is the directional Fréchet derivative. -/
theorem areaRay_deriv_eq {n k : ℕ} (A : AreaMat n k) (t : ℝ) :
    deriv (fun s : ℝ => cartesianArea (s • A)) t = (fderiv ℝ cartesianArea (t • A)) A := by
  have h := (cartesianArea_smooth.differentiable (by simp) (t • A)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => s • A) A t := by
    simpa using (hasDerivAt_id t).smul_const A
  exact (h.comp_hasDerivAt t hline).deriv

/-- Vanishing first derivative at zero. -/
theorem cartesianArea_fderiv_zero {n k : ℕ} :
    fderiv ℝ (@cartesianArea n k) 0 = 0 := by
  ext A
  have he := (areaRay_hasDeriv A 0).deriv
  rw [areaRay_deriv_eq] at he
  simpa using he

private theorem rayFactor_differentiable {n k : ℕ} (A : AreaMat n k) (t : ℝ) :
    DifferentiableAt ℝ (rayFactor A) t := by
  exact (polynomial_comp_sq_hasDeriv _ t).differentiableAt.div
    ((polynomial_comp_sq_hasDeriv (gramPolynomial A) t).sqrt (gram_eval_sq_pos A t).ne').differentiableAt
    (Real.sqrt_pos.2 (gram_eval_sq_pos A t)).ne'

/-- The second derivative on every line through zero is precisely its squared speed. -/
theorem areaRay_second {n k : ℕ} (A : AreaMat n k) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => cartesianArea (s • A)) t) (‖A‖^2) 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).mul (rayFactor_differentiable A 0).hasDerivAt
  convert hd using 1
  · ext t
    exact (areaRay_hasDeriv A t).deriv
  · simp

/-- Diagonal Hessian identity, by applying the chain rule twice. -/
theorem cartesianArea_hessian_diag {n k : ℕ} (A : AreaMat n k) :
    (fderiv ℝ (fderiv ℝ (@cartesianArea n k)) 0) A A = ‖A‖^2 := by
  have hfd := (cartesianArea_smooth.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) (0 : AreaMat n k)
  have hline : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const A
  have hd := hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp : (0 : AreaMat n k) = (0 : ℝ) • A)
  have hd' := hd.clm_apply (hasDerivAt_const (0 : ℝ) A)
  have h2 := (areaRay_second A).deriv
  rw [show (fun t : ℝ => deriv (fun s : ℝ => cartesianArea (s • A)) t) =
      (fun t : ℝ => (fderiv ℝ cartesianArea (t • A)) A) by ext t; exact areaRay_deriv_eq A t] at h2
  simpa using hd'.deriv.symm.trans h2

/-- The Hessian at zero is the Euclidean scalar product, by polarization. -/
theorem cartesianArea_hessian_zero {n k : ℕ} (A B : AreaMat n k) :
    (fderiv ℝ (fderiv ℝ (@cartesianArea n k)) 0) A B = inner ℝ A B := by
  let D := fderiv ℝ (fderiv ℝ (@cartesianArea n k)) 0
  have hSym : D A B = D B A :=
    (cartesianArea_smooth.contDiffAt (x := (0 : AreaMat n k))).isSymmSndFDerivAt (by simp) A B
  have hA := cartesianArea_hessian_diag A
  have hB := cartesianArea_hessian_diag B
  have hAB := cartesianArea_hessian_diag (A+B)
  change D A A = _ at hA
  change D B B = _ at hB
  change D (A+B) (A+B) = _ at hAB
  simp only [map_add, add_apply, hA,hB,hSym,norm_add_sq_real] at hAB
  change D A B = _
  linarith

end DeGiorgiCartesian
