module

public import problems.fu_li_reverse_rogozin.lean.GammaConvolution
public import problems.fu_li_reverse_rogozin.lean.RogozinCore
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal MeasureTheory

def signedGamma (m:ℕ) (c x:ℝ) : ℝ := gamma m (x/c)/|c|
def signedGammaLaw (m:ℕ) (c:ℝ) : Measure ℝ :=
  (gammaLaw m).map (fun x=>c*x)

theorem signedGamma_measurable (m:ℕ) (c:ℝ) : Measurable (signedGamma m c) :=
  (gamma_measurable m |>.comp (measurable_id.div_const c)).div_const _

theorem signedGamma_nonneg (m:ℕ) (c x:ℝ) : 0≤signedGamma m c x :=
  div_nonneg (gamma_nonneg m _) (abs_nonneg _)

theorem signedGamma_bound (m:ℕ) (c x:ℝ) : signedGamma m c x≤gammaPeak m/|c| :=
  div_le_div_of_nonneg_right (gamma_mode m _) (abs_nonneg _)

theorem signedGamma_integral (m:ℕ) {c:ℝ} (hc:c≠0) : ∫ x,signedGamma m c x=1 := by
  unfold signedGamma
  rw [integral_div,integral_comp_div, gamma_integral,smul_eq_mul,mul_one,div_self (abs_ne_zero.mpr hc)]

theorem signedGamma_integrable (m:ℕ) {c:ℝ} (hc:c≠0) : Integrable (signedGamma m c) volume :=
  Integrable.of_integral_ne_zero (signedGamma_integral m hc ▸ one_ne_zero)

theorem signedGammaLaw_probability (m:ℕ) (c:ℝ) : IsProbabilityMeasure (signedGammaLaw m c) := by
  let _ := gammaLaw_probability m
  unfold signedGammaLaw
  constructor
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

theorem signedGammaLaw_density (m:ℕ) {c:ℝ} (hc:c≠0) :
    signedGammaLaw m c = volume.withDensity (fun x=>ENNReal.ofReal (signedGamma m c x)) := by
  let _ := signedGammaLaw_probability m c
  let ν := (volume:Measure ℝ).withDensity (fun x=>ENNReal.ofReal (signedGamma m c x))
  have : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
      (signedGamma_integrable m hc),signedGamma_integral m hc,ENNReal.ofReal_one]
    exact ae_of_all _ (signedGamma_nonneg m c)
  change signedGammaLaw m c=ν
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  unfold signedGammaLaw gammaLaw ν
  rw [integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>c*x) _)
    (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>f x) _)]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable (fun x=>ENNReal.ofReal (gamma m x)))
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul ((signedGamma_measurable m c).ennreal_ofReal)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gamma_nonneg _ _),ENNReal.toReal_ofReal (signedGamma_nonneg _ _ _),smul_eq_mul]
  let g :ℝ→ℝ:=fun x=>gamma m x*f (c*x)
  have he : ∫ x, signedGamma m c x*f x = (∫ x,g (x/c))/|c| := by
    rw [←integral_div]
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    simp [g,signedGamma,mul_div_assoc,show c*(x/c)=x by field_simp [hc]]; ring
  rw [he,integral_comp_div,smul_eq_mul,mul_div_cancel_left₀ _ (abs_ne_zero.mpr hc)]

theorem signedGammaLaw_convolution_step (m:ℕ) (c:ℝ) :
    signedGammaLaw m c ∗ signedGammaLaw 0 c = signedGammaLaw (m+1) c := by
  let _ := gammaLaw_probability 0
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have H := Measure.map_conv_continuousLinearMap (μ:=gammaLaw m) (ν:=gammaLaw 0) L
  rw [gammaLaw_convolution_step] at H
  exact H.symm

/-- The complementary barycenter pointwise comparison integrates with the correct
Jacobian. This is the sharp lower bound for the split gamma density. -/
theorem gamma_split_integral (m:ℕ) {r:ℝ} (hr:0≤r) (hr1:r≤1) :
    gammaPeak m/(1+r) ≤ ∫ w,gamma m ((1-r)*(m:ℝ)+r*w) * gamma m w := by
  have h1 : 0<1+r := by linarith
  let f : ℝ→ℝ:=fun w=>gamma m ((1+r)*w-r*(m:ℝ))
  have hfE : ∫ w,f w = (1+r)⁻¹ := by
    let h : ℝ→ℝ:=fun w=>gamma m (w-r*(m:ℝ))
    change (∫ w,h ((1+r)*w))=_
    rw [integral_comp_mul_left,abs_of_pos (inv_pos.mpr h1),smul_eq_mul]
    have H : ∫ w,h w=1 := by
      unfold h
      rw [show (fun w:ℝ=>gamma m (w-r*(m:ℝ)))=(fun w=>gamma m (w+(-r*(m:ℝ)))) from by funext w; ring_nf]
      rw [integral_add_right_eq_self,gamma_integral]
    rw [H,mul_one]
  have hi : Integrable f volume := Integrable.of_integral_ne_zero (by rw [hfE]; positivity)
  have hj : Integrable (fun w=>gamma m ((1-r)*(m:ℝ)+r*w)*gamma m w) volume := by
    apply ((gamma_integrable m).const_mul (gammaPeak m)).mono' (by fun_prop) (ae_of_all _ fun w=> ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _))]
    exact mul_le_mul_of_nonneg_right (gamma_mode m _) (gamma_nonneg _ _)
  have H := integral_mono (hi.const_mul (gammaPeak m)) hj (gamma_product_split m r · hr hr1)
  rw [integral_const_mul,hfE] at H
  simpa only [div_eq_mul_inv] using H

/-- Actual split gamma law evaluated at the complementary mode gives the sharp
peak lower bound after arbitrary common positive dilation a+b. -/
theorem split_gamma_kernel_bound (m:ℕ) {a b:ℝ} (ha:0<a) (hb:0≤b) (hab:b≤a) :
    gammaPeak m/(a+b) ≤ kernel (signedGamma m a) (signedGammaLaw m (-b)) ((a-b)*(m:ℝ)) := by
  have hL : kernel (signedGamma m a) (signedGammaLaw m (-b)) ((a-b)*(m:ℝ)) =
      (∫ w,gamma m ((1-b/a)*(m:ℝ)+(b/a)*w)*gamma m w)/a := by
    unfold kernel signedGammaLaw gammaLaw
    rw [integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>(-b)*x) _) (by
      apply ((signedGamma_measurable m a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable (fun x=>ENNReal.ofReal (gamma m x)))
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),←integral_div]
    apply integral_congr_ae (ae_of_all _ fun w=> ?_)
    rw [ENNReal.toReal_ofReal (gamma_nonneg m w),smul_eq_mul,signedGamma,abs_of_pos ha]
    rw [show ((a-b)*(m:ℝ)-(-b)*w)/a=(1-b/a)*(m:ℝ)+(b/a)*w by field_simp [ha.ne']; ring]
    ring
  rw [hL]
  have H := gamma_split_integral m (div_nonneg hb ha.le) ((div_le_one ha).mpr hab)
  have he : gammaPeak m/(a+b)= (gammaPeak m/(1+b/a))/a := by
    field_simp [ha.ne',show a+b≠0 by positivity]
  rw [he]
  exact div_le_div_of_nonneg_right H ha.le

end ReverseRogozin
#print axioms ReverseRogozin.signedGammaLaw_density
#print axioms ReverseRogozin.signedGammaLaw_convolution_step
#print axioms ReverseRogozin.gamma_split_integral
#print axioms ReverseRogozin.split_gamma_kernel_bound
