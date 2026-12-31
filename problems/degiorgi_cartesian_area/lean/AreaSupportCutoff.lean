module

public import problems.degiorgi_cartesian_area.lean.AreaSupportCalculus

@[expose] public section

namespace DeGiorgiCartesian

open Set Filter
open scoped NNReal

/-- The area density's quadratic Taylor polynomial. -/
noncomputable def areaQuadratic {E : Type*} [NormedAddCommGroup E] (A : E) : ℝ :=
  1 + ‖A‖^2 / 2

section Quadratic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quadratic_smooth : ContDiff ℝ ⊤ (@areaQuadratic E _) := by
  unfold areaQuadratic
  exact contDiff_const.add ((contDiff_norm_sq ℝ).div_const 2)

theorem quadratic_fderiv (A : E) : fderiv ℝ areaQuadratic A = innerSL ℝ A := by
  have hd := ((hasStrictFDerivAt_norm_sq A).hasFDerivAt.const_smul (1/2 : ℝ)).const_add 1
  have h : HasFDerivAt areaQuadratic (innerSL ℝ A) A := by
    convert hd using 1
    · ext x
      simp [areaQuadratic, div_eq_mul_inv, mul_comm]
    · ext y
      simp [two_smul, smul_eq_mul]
      ring
  exact h.fderiv

theorem quadratic_gradient [CompleteSpace E] (A : E) : gradient areaQuadratic A = A := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, quadratic_fderiv]
  rfl

theorem quadratic_hessian (A B C : E) : hessian areaQuadratic A B C = inner ℝ B C := by
  unfold hessian
  have h : fderiv ℝ (@areaQuadratic E _) = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) :=
    funext quadratic_fderiv
  rw [h, ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := A)).fderiv]
  rfl

end Quadratic

/-- The remainder after the exact quadratic Taylor jet. -/
noncomputable def areaRemainder {n k : ℕ} (A : AreaMat n k) : ℝ :=
  cartesianArea A - areaQuadratic A

theorem areaRemainder_smooth {n k : ℕ} : ContDiff ℝ ⊤ (@areaRemainder n k) :=
  cartesianArea_smooth.sub quadratic_smooth

@[simp] theorem areaRemainder_zero {n k : ℕ} : areaRemainder (0 : AreaMat n k) = 0 := by
  simp [areaRemainder, areaQuadratic]

theorem areaRemainder_fderiv_zero {n k : ℕ} : fderiv ℝ (@areaRemainder n k) 0 = 0 := by
  change fderiv ℝ (cartesianArea - areaQuadratic) 0 = _
  rw [fderiv_sub (cartesianArea_smooth.differentiable (by simp) _)
    (quadratic_smooth.differentiable (by simp) _), cartesianArea_fderiv_zero, quadratic_fderiv]
  simp

theorem areaRemainder_hessian_zero {n k : ℕ} : hessian (@areaRemainder n k) 0 = 0 := by
  have hder : fderiv ℝ (@areaRemainder n k) = fderiv ℝ cartesianArea - fderiv ℝ areaQuadratic := by
    ext x : 1
    exact fderiv_sub (cartesianArea_smooth.differentiable (by simp) x)
      (quadratic_smooth.differentiable (by simp) x)
  unfold hessian
  rw [hder, fderiv_sub
    ((cartesianArea_smooth.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) _)
    ((quadratic_smooth.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) _)]
  ext A B
  simp only [sub_apply, zero_apply]
  rw [cartesianArea_hessian_zero]
  exact sub_eq_zero.mpr (quadratic_hessian (0 : AreaMat n k) A B).symm

/-- Fixed smooth radial cutoff, one on the unit ball and zero at radius two and beyond. -/
noncomputable def areaCutoff {E : Type*} [NormedAddCommGroup E] (A : E) : ℝ :=
  Real.smoothTransition ((4 - ‖A‖^2)/3)

section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cutoff_smooth : ContDiff ℝ 2 (@areaCutoff E _) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

omit [InnerProductSpace ℝ E] in
theorem cutoff_one {x : E} (hx : ‖x‖ ≤ 1) : areaCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] in
theorem cutoff_zero {x : E} (hx : 2 ≤ ‖x‖) : areaCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] in
theorem cutoff_norm_le (x : E) : ‖areaCutoff x‖ ≤ 1 := by
  unfold areaCutoff
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

variable [ProperSpace E]

/-- The fixed cutoff has bounded first and second derivatives on the radius-two ball. -/
theorem cutoff_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ x : E, ‖x‖ ≤ 2 →
    ‖fderiv ℝ areaCutoff x‖ ≤ K ∧ ‖hessian areaCutoff x‖ ≤ K := by
  have hC1 := (@cutoff_smooth E _ _).continuous_fderiv (by norm_num)
  have hC2 := ((@cutoff_smooth E _ _).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  obtain ⟨K1,hK1⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hC1.continuousOn
  obtain ⟨K2,hK2⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hC2.continuousOn
  refine ⟨max 1 (max K1 K2),le_max_left _ _,?_⟩
  intro x hx
  have hx' : x ∈ Metric.closedBall (0 : E) 2 := by simpa using hx
  exact ⟨(hK1 x hx').trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hK2 x hx').trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Cutoff

/-- Smooth surrogate defined with a radial cutoff of the actual Cartesian area remainder. -/
noncomputable def areaSurrogateFn {n k : ℕ} (r : ℝ) (A : AreaMat n k) : ℝ :=
  areaQuadratic A + areaCutoff (r⁻¹ • A) * areaRemainder A

/-- The surrogate agrees with the area integrand on the closed radius-`r` ball. -/
theorem areaSurrogateFn_agree {n k : ℕ} {r : ℝ} (hr : 0 < r) (A : AreaMat n k)
    (hA : ‖A‖ ≤ r) : areaSurrogateFn r A = cartesianArea A := by
  have h : ‖r⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [← div_eq_inv_mul, div_le_iff₀ hr]
    linarith
  simp [areaSurrogateFn, cutoff_one h, areaRemainder]

set_option maxHeartbeats 500000 in
theorem areaSurrogateFn_smooth {n k : ℕ} (r : ℝ) : ContDiff ℝ 2 (@areaSurrogateFn n k r) := by
  have hQ : ContDiff ℝ 2 (@areaQuadratic (AreaMat n k) _) := quadratic_smooth.of_le (by simp)
  have hC : ContDiff ℝ 2 (fun A : AreaMat n k => areaCutoff (r⁻¹ • A)) :=
    (@cutoff_smooth (AreaMat n k) _ _).comp (by fun_prop)
  have hE : ContDiff ℝ 2 (@areaRemainder n k) := areaRemainder_smooth.of_le (by simp)
  exact hQ.add (hC.mul hE)

theorem areaSurrogateFn_invariant {n k : ℕ} (r : ℝ) : AreaInvariant (@areaSurrogateFn n k r) := by
  intro A L R hL hR
  have hN := areaNorm_invariant A L R hL hR
  have hA := cartesianArea_invariant A L R hL hR
  simp [areaSurrogateFn, areaQuadratic, areaCutoff, areaRemainder, norm_smul,hN,hA]

/-- Quantitative surrogate data, whose existence is established below. -/
structure AreaSurrogate (n k : ℕ) (η : NNReal) where
  F : AreaMat n k → ℝ
  smooth : ContDiff ℝ 2 F
  invariant : AreaInvariant F
  radius : ℝ
  radius_pos : 0 < radius
  agreement : ∀ A, ‖A‖ < radius → F A = cartesianArea A
  derivAgreement : ∀ A, ‖A‖ < radius → gradient F A = gradient cartesianArea A
  perturb : LipschitzWith η (fun A => gradient F A - A)

end DeGiorgiCartesian
