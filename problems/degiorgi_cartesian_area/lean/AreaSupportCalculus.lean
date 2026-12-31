module

public import problems.degiorgi_cartesian_area.lean.AreaSupportJet
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

namespace DeGiorgiCartesian

open Set Filter
open scoped NNReal

section GeneralCalculus
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Second Fréchet derivative, viewed as a continuous bilinear map. -/
noncomputable def hessian (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

/-- First derivative of a dilation. -/
theorem fderiv_dilation {f : E → G} (c : ℝ) (hf : Differentiable ℝ f) (x : E) :
    fderiv ℝ (fun y => f (c • y)) x = c • fderiv ℝ f (c • x) := by
  have hline : HasFDerivAt (fun y : E => c • y) (c • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).const_smul c)
  have hd := (hf (c • x)).hasFDerivAt.comp x hline
  change fderiv ℝ (f ∘ fun y => c • y) x = _
  rw [hd.fderiv]
  ext y
  simp

/-- Second derivative of a dilation. -/
theorem hessian_dilation {f : E → ℝ} (c : ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    hessian (fun y => f (c • y)) x = (c^2) • hessian f (c • x) := by
  have hD : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold hessian
  rw [show fderiv ℝ (fun y => f (c • y)) = (fun y => c • fderiv ℝ f (c • y)) by
    ext y : 1; exact fderiv_dilation c hD y]
  have hDDil : DifferentiableAt ℝ (fun y => fderiv ℝ f (c • y)) x :=
    (hDD (c • x)).comp x (by fun_prop)
  rw [fderiv_fun_const_smul hDDil c, fderiv_dilation c hDD, smul_smul, pow_two]

/-- Product Hessian estimate used by the radial cutoff. No surrogate is assumed. -/
theorem hessian_mul_bound {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ‖hessian (fun y => f y * g y) x‖ ≤
      ‖f x‖ * ‖hessian g x‖ + ‖g x‖ * ‖hessian f x‖ +
        2 * ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have hfdd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgdd := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hmul : fderiv ℝ (fun y => f y * g y) =
      (fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y) := by
    ext y : 1
    exact fderiv_mul (hfd y) (hgd y)
  unfold hessian
  rw [hmul]
  change ‖fderiv ℝ (f • fderiv ℝ g + g • fderiv ℝ f) x‖ ≤ _
  rw [fderiv_add ((hfd x).smul (hgdd x)) ((hgd x).smul (hfdd x)),
    fderiv_smul (hfd x) (hgdd x), fderiv_smul (hgd x) (hfdd x)]
  let A1 : E →L[ℝ] E →L[ℝ] ℝ := f x • fderiv ℝ (fderiv ℝ g) x
  let A2 : E →L[ℝ] E →L[ℝ] ℝ := (fderiv ℝ f x).smulRight (fderiv ℝ g x)
  let A3 : E →L[ℝ] E →L[ℝ] ℝ := g x • fderiv ℝ (fderiv ℝ f) x
  let A4 : E →L[ℝ] E →L[ℝ] ℝ := (fderiv ℝ g x).smulRight (fderiv ℝ f x)
  change ‖(A1+A2)+(A3+A4)‖ ≤ _
  have h1 : ‖A1‖ ≤ ‖f x‖ * ‖fderiv ℝ (fderiv ℝ g) x‖ := ContinuousLinearMap.opNorm_smul_le _ _
  have h2 : ‖A2‖ = ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ :=
    ContinuousLinearMap.norm_smulRight_apply _ _
  have h3 : ‖A3‖ ≤ ‖g x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := ContinuousLinearMap.opNorm_smul_le _ _
  have h4 : ‖A4‖ = ‖fderiv ℝ g x‖ * ‖fderiv ℝ f x‖ :=
    ContinuousLinearMap.norm_smulRight_apply _ _
  calc
    ‖(A1+A2)+(A3+A4)‖ ≤ ‖A1+A2‖ + ‖A3+A4‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ (‖A1‖ + ‖A2‖) + (‖A3‖ + ‖A4‖) := add_le_add (ContinuousLinearMap.opNorm_add_le A1 A2) (ContinuousLinearMap.opNorm_add_le A3 A4)
    _ ≤ _ := by rw [h2,h4]; linarith

/-- A remainder with zero first-order jet and small Hessian has small first derivative and value. -/
theorem remainder_bounds {f : E → ℝ} (hf : ContDiff ℝ 2 f) {r e : ℝ} (hr : 0 ≤ r)
    (he : 0 ≤ e) (hf0 : f 0 = 0) (hD0 : fderiv ℝ f 0 = 0)
    (hH : ∀ x, ‖x‖ ≤ r → ‖hessian f x‖ ≤ e) (x : E) (hx : ‖x‖ ≤ r) :
    ‖fderiv ℝ f x‖ ≤ e * ‖x‖ ∧ ‖f x‖ ≤ e * r * ‖x‖ := by
  have hD := hf.differentiable (by norm_num)
  have hDD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hzero : (0 : E) ∈ Metric.closedBall 0 r := by simpa using hr
  have hxc : x ∈ Metric.closedBall 0 r := by simpa using hx
  have hbound (y : E) (hy : ‖y‖ ≤ r) : ‖fderiv ℝ f y‖ ≤ e * ‖y‖ := by
    have hyc : y ∈ Metric.closedBall 0 r := by simpa using hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hDD z) (fun z hz => hH z (by simpa using hz)) (convex_closedBall 0 r) hzero hyc
    simpa [hD0] using h
  refine ⟨hbound x hx,?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hD z) (fun z hz => (hbound z (by simpa using hz)).trans
      (mul_le_mul_of_nonneg_left (by simpa using hz) he)) (convex_closedBall 0 r) hzero hxc
  simpa [hf0] using h

/-- A uniform Hessian bound gives a global Lipschitz first derivative. -/
theorem hessian_bound_lipschitz {f : E → ℝ} (hf : ContDiff ℝ 2 f) (η : NNReal)
    (h : ∀ x, ‖hessian f x‖ ≤ η) : LipschitzWith η (fderiv ℝ f) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hDD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hDD z) (fun z _ => h z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)

end GeneralCalculus
end DeGiorgiCartesian
