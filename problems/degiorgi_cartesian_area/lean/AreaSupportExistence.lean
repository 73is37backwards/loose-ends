module

public import problems.degiorgi_cartesian_area.lean.AreaSupportCutoff

@[expose] public section

namespace DeGiorgiCartesian

open Set Filter
open scoped NNReal Topology

/-- The nonquadratic part of the surrogate. -/
noncomputable def areaPatch {n k : ℕ} (r : ℝ) (A : AreaMat n k) : ℝ :=
  areaCutoff (r⁻¹ • A) * areaRemainder A

theorem areaPatch_smooth {n k : ℕ} (r : ℝ) : ContDiff ℝ 2 (@areaPatch n k r) := by
  have hC : ContDiff ℝ 2 (fun A : AreaMat n k => areaCutoff (r⁻¹ • A)) :=
    (@cutoff_smooth (AreaMat n k) _ _).comp (by fun_prop)
  exact hC.mul (areaRemainder_smooth.of_le (by simp))

/-- Continuity of the zero remainder Hessian gives arbitrarily small bounds in a neighborhood. -/
theorem areaRemainder_small_hessian {n k : ℕ} {e : ℝ} (he : 0 < e) :
    ∃ s > 0, ∀ A : AreaMat n k, ‖A‖ ≤ s → ‖hessian areaRemainder A‖ ≤ e := by
  have hC : Continuous (hessian (@areaRemainder n k)) :=
    (areaRemainder_smooth.fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)
  have hN' : Continuous (fun A : AreaMat n k => ‖hessian areaRemainder A‖) :=
    Continuous.norm (E := AreaMat n k →L[ℝ] AreaMat n k →L[ℝ] ℝ) hC
  have hN : ContinuousAt (fun A : AreaMat n k => ‖hessian areaRemainder A‖) 0 := hN'.continuousAt
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp hN _ he
  refine ⟨ε/2,by linarith,?_⟩
  intro A hA
  have hdist : dist A (0 : AreaMat n k) < ε := by rw [dist_zero_right]; linarith
  have hsmall := h hdist
  rw [areaRemainder_hessian_zero, ContinuousLinearMap.opNorm_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] at hsmall
  exact hsmall.le

/-- The radial cutoff and zero quadratic jet force a uniformly small patch Hessian. -/
theorem areaPatch_hessian_bound {n k : ℕ} {r e K : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (hK : 1 ≤ K)
    (hC : ∀ A : AreaMat n k, ‖A‖ ≤ 2 →
      ‖fderiv ℝ areaCutoff A‖ ≤ K ∧ ‖hessian areaCutoff A‖ ≤ K)
    (hE : ∀ A : AreaMat n k, ‖A‖ ≤ 2*r → ‖hessian areaRemainder A‖ ≤ e) :
    ∀ A : AreaMat n k, ‖hessian (areaPatch r) A‖ ≤ e*(1+8*K) := by
  intro A
  by_cases hA : ‖A‖ ≤ 2*r
  · let c : AreaMat n k → ℝ := fun y => areaCutoff (r⁻¹ • y)
    have hc : ContDiff ℝ 2 c := (@cutoff_smooth (AreaMat n k) _ _).comp (by fun_prop)
    have hRem : ContDiff ℝ 2 (@areaRemainder n k) := areaRemainder_smooth.of_le (by simp)
    have hK0 : 0 ≤ K := by linarith
    have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
    have hx : ‖r⁻¹ • A‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrinv, ← div_eq_inv_mul, div_le_iff₀ hr]
      linarith
    obtain ⟨hdc,hhc⟩ := hC _ hx
    have hcn : ‖c A‖ ≤ 1 := cutoff_norm_le _
    have hd : ‖fderiv ℝ c A‖ ≤ K/r := by
      rw [show c = (fun y : AreaMat n k => areaCutoff (r⁻¹ • y)) from rfl,
        fderiv_dilation r⁻¹ (cutoff_smooth.differentiable (by norm_num))]
      calc
        ‖r⁻¹ • fderiv ℝ areaCutoff (r⁻¹ • A)‖ ≤ ‖r⁻¹‖ * ‖fderiv ℝ areaCutoff (r⁻¹ • A)‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ _ := by rw [Real.norm_eq_abs, abs_of_pos hrinv, div_eq_inv_mul];
                    exact mul_le_mul_of_nonneg_left hdc hrinv.le
    have hh : ‖hessian c A‖ ≤ K/r^2 := by
      rw [show c = (fun y : AreaMat n k => areaCutoff (r⁻¹ • y)) from rfl,
        hessian_dilation r⁻¹ cutoff_smooth]
      calc
        ‖(r⁻¹)^2 • hessian areaCutoff (r⁻¹ • A)‖ ≤ ‖(r⁻¹)^2‖ * ‖hessian areaCutoff (r⁻¹ • A)‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ _ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_eq_mul_inv, inv_pow, mul_comm K]
          exact mul_le_mul_of_nonneg_left hhc (by positivity)
    obtain ⟨hRE1,hRE2⟩ := remainder_bounds hRem (by linarith : 0 ≤ 2*r) he
      areaRemainder_zero areaRemainder_fderiv_zero hE A hA
    have hR1 : ‖fderiv ℝ areaRemainder A‖ ≤ 2*e*r := by
      calc _ ≤ e*‖A‖ := hRE1
           _ ≤ 2*e*r := by nlinarith [mul_le_mul_of_nonneg_left hA he]
    have hR2 : ‖areaRemainder A‖ ≤ 4*e*r^2 := by
      calc _ ≤ e*(2*r)*‖A‖ := hRE2
           _ ≤ 4*e*r^2 := by nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ e*(2*r))]
    have hTerm1 : ‖c A‖ * ‖hessian areaRemainder A‖ ≤ e := by
      calc _ ≤ 1*e := mul_le_mul hcn (hE A hA) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
           _ = _ := one_mul _
    have hTerm2 : ‖areaRemainder A‖ * ‖hessian c A‖ ≤ 4*e*K := by
      calc _ ≤ (4*e*r^2)*(K/r^2) := mul_le_mul hR2 hh (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
           _ = _ := by field_simp
    have hTerm3 : ‖fderiv ℝ c A‖ * ‖fderiv ℝ areaRemainder A‖ ≤ 2*e*K := by
      calc _ ≤ (K/r)*(2*e*r) := mul_le_mul hd hR1 (norm_nonneg _) (by positivity)
           _ = _ := by field_simp
    have hhP := hessian_mul_bound hc hRem A
    change ‖hessian (areaPatch r) A‖ ≤ _ at hhP
    exact hhP.trans (by nlinarith)
  · have houtside : 2*r < ‖A‖ := lt_of_not_ge hA
    have hN : ∀ᶠ B : AreaMat n k in 𝓝 A, 2*r < ‖B‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds houtside
    have hEq : areaPatch r =ᶠ[𝓝 A] (fun _ : AreaMat n k => (0 : ℝ)) := by
      filter_upwards [hN] with B hB
      have hb : 2 ≤ ‖r⁻¹ • B‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul, le_div_iff₀ hr]
        linarith
      simp [areaPatch, cutoff_zero hb]
    have hder := (hEq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    unfold hessian
    rw [hder]
    have hconst : fderiv ℝ (fun _ : AreaMat n k => (0 : ℝ)) =
        fun _ => (0 : AreaMat n k →L[ℝ] ℝ) := by ext B : 1; simp
    have h2 : fderiv ℝ (fun _ : AreaMat n k => (0 : AreaMat n k →L[ℝ] ℝ)) A = 0 := by simp
    rw [hconst,h2,ContinuousLinearMap.opNorm_zero]
    nlinarith

/-- Transfer a Lipschitz Fréchet derivative to the actual Euclidean gradient by Riesz isometry. -/
theorem lipschitz_gradient_of_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {η : NNReal}
    (h : LipschitzWith η (fderiv ℝ f)) : LipschitzWith η (gradient f) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro A B
  calc
    ‖gradient f A - gradient f B‖ = ‖(InnerProductSpace.toDual ℝ E) (gradient f A-gradient f B)‖ :=
      (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖fderiv ℝ f A-fderiv ℝ f B‖ := by rw [map_sub,toDual_gradient,toDual_gradient]
    _ ≤ _ := h.norm_sub_le A B

/-- Against the actual Cartesian area, a smooth, bi-orthogonally invariant surrogate exists
with arbitrarily small global Lipschitz gradient perturbation and exact local agreement. -/
theorem exists_areaSurrogate (n k : ℕ) (η : NNReal) (hη : 0 < η) :
    Nonempty (AreaSurrogate n k η) := by
  obtain ⟨K,hK,hC⟩ := @cutoff_bounds (AreaMat n k) _ _ _
  let e : ℝ := (η : ℝ)/(1+8*K)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨s,hs,hE⟩ := areaRemainder_small_hessian (n := n) (k := k) he
  let r := s/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsmall : ∀ A : AreaMat n k, ‖A‖ ≤ 2*r → ‖hessian areaRemainder A‖ ≤ e := by
    intro A hA
    exact hE A (by dsimp [r] at hA; linarith)
  have hhess : ∀ A : AreaMat n k, ‖hessian (areaPatch r) A‖ ≤ (η : ℝ) := by
    intro A
    have h := areaPatch_hessian_bound hr he.le hK hC hsmall A
    convert h using 1
    dsimp [e]
    field_simp
  have hlip := lipschitz_gradient_of_fderiv (hessian_bound_lipschitz (areaPatch_smooth r) η hhess)
  let F : AreaMat n k → ℝ := areaSurrogateFn r
  have hAgreement : ∀ A : AreaMat n k, ‖A‖ < r → F A = cartesianArea A :=
    fun A hA => areaSurrogateFn_agree hr A hA.le
  have hDerAgreement : ∀ A : AreaMat n k, ‖A‖ < r → gradient F A = gradient cartesianArea A := by
    intro A hA
    have hN : ∀ᶠ B : AreaMat n k in 𝓝 A, ‖B‖ < r :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hA
    have hEq : F =ᶠ[𝓝 A] cartesianArea := by
      filter_upwards [hN] with B hb
      exact hAgreement B hb
    exact hEq.gradient_eq
  have hPert : (fun A => gradient F A-A) = gradient (areaPatch r) := by
    ext A : 1
    apply (InnerProductSpace.toDual ℝ (AreaMat n k)).injective
    rw [map_sub,toDual_gradient,toDual_gradient]
    change fderiv ℝ F A - innerSL ℝ A = _
    rw [← quadratic_fderiv]
    change fderiv ℝ (areaQuadratic + areaPatch r) A - fderiv ℝ areaQuadratic A = _
    rw [fderiv_add (quadratic_smooth.differentiable (by simp) A)
      ((areaPatch_smooth r).differentiable (by norm_num) A)]
    abel
  refine ⟨⟨F,areaSurrogateFn_smooth r,areaSurrogateFn_invariant r,r,hr,hAgreement,hDerAgreement,?_⟩⟩
  rw [hPert]
  exact hlip

end DeGiorgiCartesian
