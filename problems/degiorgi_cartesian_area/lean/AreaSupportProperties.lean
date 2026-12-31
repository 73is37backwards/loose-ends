module

public import problems.degiorgi_cartesian_area.lean.AreaSupportExistence

@[expose] public section

namespace DeGiorgiCartesian

open Set
open scoped NNReal RealInnerProductSpace

section GradientConvexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Monotonicity of the gradient gives convexity, by restricting to each line. -/
theorem convex_of_gradient_monotone {H : E → ℝ} (hD : Differentiable ℝ H)
    (hM : ∀ X Y, 0 ≤ inner ℝ (gradient H X-gradient H Y) (X-Y)) :
    ConvexOn ℝ univ H := by
  refine ⟨convex_univ,?_⟩
  intro P hP Q hQ a b ha hb hab
  let D := Q-P
  let g : ℝ → ℝ := fun t => H (t • D + P)
  have hDer (t : ℝ) : HasDerivAt g (inner ℝ (gradient H (t • D + P)) D) t := by
    rw [inner_gradient_left]
    have ht : HasDerivAt (fun s : ℝ => s • D + P) D t := by
      simpa using ((hasDerivAt_id t).smul_const D).add_const P
    exact (hD (t • D + P)).hasFDerivAt.comp_hasDerivAt t ht
  have hMon : Monotone (deriv g) := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · rfl
    rw [(hDer s).deriv,(hDer t).deriv]
    have hd : (t • D + P) - (s • D + P) = (t-s) • D := by
      rw [sub_smul]
      abel
    have h := hM (t • D + P) (s • D + P)
    rw [hd,real_inner_smul_right,inner_sub_left] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hst))
  have hC := hMon.convexOn_univ_of_deriv (fun t => (hDer t).differentiableAt)
  have h := hC.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have hcoef : a = 1-b := by linarith
  have he : b • (Q-P)+P = a • P+b • Q := by
    rw [hcoef,sub_smul,one_smul,smul_sub]
    abel
  change g (a*0+b*1) ≤ a*g 0+b*g 1 at h
  simp only [mul_zero,mul_one,zero_add] at h
  change H (b • D+P) ≤ a*H (0 • D+P)+b*H (1 • D+P) at h
  simp only [zero_smul,zero_add,one_smul,D,sub_add_cancel,he] at h
  exact h

/-- Gradient of a difference of differentiable functions. -/
theorem gradient_sub_diff {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (A : E) : gradient (f-g) A = gradient f A-gradient g A := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [map_sub,toDual_gradient,toDual_gradient,toDual_gradient,fderiv_sub (hf A) (hg A)]

/-- Gradient of a scaled quadratic, with its exact coefficient. -/
theorem gradient_scaled_quadratic (c : ℝ) (A : E) :
    gradient (fun X => c • areaQuadratic X) A = c • A := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_fun_const_smul (quadratic_smooth.differentiable (by simp) A),
    quadratic_fderiv, map_smulₛₗ]
  rfl

end GradientConvexity

namespace AreaSurrogate

variable {n k : ℕ} {η : NNReal} (S : AreaSurrogate n k η)

/-- Surrogate value at the zero-gradient point. -/
@[simp] theorem value_zero : S.F 0 = 1 := by
  rw [S.agreement 0 (by simpa using S.radius_pos), cartesianArea_zero]

/-- Exact derivative agreement at zero. -/
@[simp] theorem gradient_zero : gradient S.F 0 = 0 := by
  rw [S.derivAgreement 0 (by simpa using S.radius_pos)]
  unfold gradient
  rw [cartesianArea_fderiv_zero,map_zero]

/-- The actual Fréchet derivative is represented by the surrogate gradient. -/
theorem hasFDerivAt_gradient (A : AreaMat n k) :
    HasFDerivAt S.F (innerSL ℝ (gradient S.F A)) A := by
  exact ((S.smooth.differentiable (by norm_num) A).hasGradientAt).hasFDerivAt

/-- Two-sided gradient inner-product bounds from the Lipschitz perturbation. -/
theorem monotonicity_bounds (A B : AreaMat n k) :
    (1-(η : ℝ))*‖A-B‖^2 ≤ inner ℝ (gradient S.F A-gradient S.F B) (A-B) ∧
      inner ℝ (gradient S.F A-gradient S.F B) (A-B) ≤ (1+(η : ℝ))*‖A-B‖^2 := by
  let P := (gradient S.F A-A) - (gradient S.F B-B)
  have hP : ‖P‖ ≤ (η : ℝ)*‖A-B‖ := S.perturb.norm_sub_le A B
  have hDiff : gradient S.F A-gradient S.F B = (A-B)+P := by dsimp [P]; abel
  have hI := (abs_le.mp (abs_real_inner_le_norm P (A-B)))
  have hM := mul_le_mul_of_nonneg_right hP (norm_nonneg (A-B))
  rw [hDiff,inner_add_left,real_inner_self_eq_norm_sq]
  constructor <;> nlinarith [hI.1,hI.2]

/-- Strong monotonicity of the surrogate gradient. -/
theorem strongMonotone (A B : AreaMat n k) :
    (1-(η : ℝ))*‖A-B‖^2 ≤ inner ℝ (gradient S.F A-gradient S.F B) (A-B) :=
  (S.monotonicity_bounds A B).1

/-- Global Lipschitz bound for the actual gradient. -/
theorem gradient_lipschitz (A B : AreaMat n k) :
    ‖gradient S.F A-gradient S.F B‖ ≤ (1+(η : ℝ))*‖A-B‖ := by
  let P := (gradient S.F A-A) - (gradient S.F B-B)
  have hP : ‖P‖ ≤ (η : ℝ)*‖A-B‖ := S.perturb.norm_sub_le A B
  have hDiff : gradient S.F A-gradient S.F B = (A-B)+P := by dsimp [P]; abel
  rw [hDiff]
  calc _ ≤ ‖A-B‖ + ‖P‖ := norm_add_le _ _
       _ ≤ _ := by linarith

/-- For perturbation smaller than one, the surrogate is globally convex. -/
theorem convex (hη : (η : ℝ) < 1) : ConvexOn ℝ univ S.F := by
  apply convex_of_gradient_monotone (S.smooth.differentiable (by norm_num))
  intro A B
  exact (mul_nonneg (by linarith) (sq_nonneg _)).trans (S.strongMonotone A B)

/-- Exact two-sided quadratic growth (derived, not assumed in the surrogate definition). -/
theorem growth (_hη : (η : ℝ) < 1) (A : AreaMat n k) :
    1+((1-(η : ℝ))/2)*‖A‖^2 ≤ S.F A ∧ S.F A ≤ 1+((1+(η : ℝ))/2)*‖A‖^2 := by
  let c := 1-(η : ℝ)
  let C := 1+(η : ℝ)
  let lo : AreaMat n k → ℝ := S.F - (fun X => c • areaQuadratic X)
  let hi : AreaMat n k → ℝ := (fun X => C • areaQuadratic X) - S.F
  have hQ (v : ℝ) : Differentiable ℝ (fun X : AreaMat n k => v • areaQuadratic X) :=
    quadratic_smooth.differentiable (by simp) |>.const_smul v
  have hF := S.smooth.differentiable (by norm_num)
  have hlo : Differentiable ℝ lo := hF.sub (hQ c)
  have hhi : Differentiable ℝ hi := (hQ C).sub hF
  have hGL (X : AreaMat n k) : gradient lo X = gradient S.F X-c • X := by
    rw [show lo = S.F - (fun X => c • areaQuadratic X) from rfl, gradient_sub_diff hF (hQ c),
      gradient_scaled_quadratic]
  have hGH (X : AreaMat n k) : gradient hi X = C • X-gradient S.F X := by
    rw [show hi = (fun X => C • areaQuadratic X) - S.F from rfl, gradient_sub_diff (hQ C) hF,
      gradient_scaled_quadratic]
  have hCL : ConvexOn ℝ univ lo := by
    apply convex_of_gradient_monotone hlo
    intro X Y
    rw [hGL,hGL]
    have he : (gradient S.F X-c • X)-(gradient S.F Y-c • Y) =
        (gradient S.F X-gradient S.F Y)-c • (X-Y) := by rw [smul_sub]; abel
    rw [he,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (S.strongMonotone X Y)
  have hCH : ConvexOn ℝ univ hi := by
    apply convex_of_gradient_monotone hhi
    intro X Y
    rw [hGH,hGH]
    have he : (C • X-gradient S.F X)-(C • Y-gradient S.F Y) =
        C • (X-Y)-(gradient S.F X-gradient S.F Y) := by rw [smul_sub]; abel
    rw [he,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (S.monotonicity_bounds X Y).2
  have hl := convexOn_tangent hCL (mem_univ (0 : AreaMat n k)) (mem_univ A) (hlo 0).hasFDerivAt
  have hu := convexOn_tangent hCH (mem_univ (0 : AreaMat n k)) (mem_univ A) (hhi 0).hasFDerivAt
  rw [← inner_gradient_left,hGL,S.gradient_zero,smul_zero,sub_zero,inner_zero_left,add_zero] at hl
  rw [← inner_gradient_left,hGH,S.gradient_zero,smul_zero,sub_zero,inner_zero_left,add_zero] at hu
  dsimp [lo,hi,areaQuadratic] at hl hu
  simp [S.value_zero] at hl hu
  dsimp [c,C] at hl hu
  exact ⟨by linarith, by linarith⟩

/-- Global supporting planes of the actual nonconvex area at every small matrix,
with the surrogate gradient exactly equal to the true area gradient there. -/
theorem globalSupport (hη : (η : ℝ) < 1) :
    ∃ b > 0, b < S.radius ∧ ∀ P, ‖P‖ ≤ b → ∀ Q,
      cartesianArea P + inner ℝ (gradient S.F P) (Q-P) ≤ cartesianArea Q := by
  let d := S.radius/2
  have hd : 0 < d := by dsimp [d]; linarith [S.radius_pos]
  have hC : ConvexOn ℝ (Metric.closedBall (0 : AreaMat n k) d) cartesianArea := by
    apply ((S.convex hη).subset (subset_univ _) (convex_closedBall 0 d)).congr
    intro A hA
    have hA' : ‖A‖ ≤ d := by simpa using hA
    apply S.agreement A
    dsimp [d] at hA'
    linarith [S.radius_pos]
  obtain ⟨b,hb,hbd,hS⟩ := global_support_radius hd cartesianArea_zero cartesianArea_lower hC
    (cartesianArea_smooth.differentiable (by simp))
    (cartesianArea_smooth.continuous_fderiv (by simp)).continuousAt cartesianArea_fderiv_zero
  have hbr : b < S.radius := by dsimp [d] at hbd; linarith [S.radius_pos]
  refine ⟨b,hb,hbr,?_⟩
  intro P hP Q
  rw [S.derivAgreement P (hP.trans_lt hbr),inner_gradient_left]
  exact hS P hP Q

end AreaSurrogate
end DeGiorgiCartesian
