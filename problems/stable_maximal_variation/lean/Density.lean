module

public import problems.stable_maximal_variation.lean.Flow
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 950000
open MeasureTheory Set Real Filter
open scoped FourierTransform
noncomputable section
namespace StableMaximal

def symbol (α t w : ℝ) : ℝ := heat α t |(2*π)*w|

/-- A continuous probability density with the actual Fourier transform of the symmetric
stable kernel; there are no hypotheses about variation, curvature or the maximal operator. -/
structure IsStableDensity (α t : ℝ) (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  integ : Integrable p
  mass : (∫ y, p y)=1
  nonneg : ∀ y, 0 ≤ p y
  fourier : 𝓕 (fun y => (p y : ℂ)) = fun w => (symbol α t w : ℂ)

theorem symbol_integrable {α t : ℝ} (ha : 0 < α) (ht : 0 < t) : Integrable (symbol α t) := by
  have hp : 0 < ∫ k in Ioi (0:ℝ), heat α t k := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le) (heat_integrable ha ht)).mpr
    have hh : Function.support (heat α t) = univ := by ext k; simp [Function.mem_support,heat,ne_of_gt (exp_pos _)]
    change 0<volume (Function.support (heat α t) ∩ Ioi 0)
    rw [hh,univ_inter,Real.volume_Ioi]; exact ENNReal.zero_lt_top
  have hg : Integrable (fun k : ℝ => heat α t |k|) := by
    by_contra hn
    have he := integral_undef hn
    rw [integral_comp_abs] at he
    linarith
  exact hg.comp_mul_left' (show 2*π ≠ 0 by positivity)

theorem stable_density_eq_px {α t : ℝ} (ha : 0<α) (ht : 0<t) {p : ℝ → ℝ} (hp : IsStableDensity α t p) (x : ℝ) :
    p x = px α t x := by
  have hi := symbol_integrable ha ht
  have hif : Integrable (𝓕 (fun y => (p y : ℂ))) := by rw [hp.fourier]; exact hi.ofReal
  have hv := hp.integ.ofReal.fourierInv_fourier_eq hif (v:=x) (Complex.continuous_ofReal.comp hp.cont).continuousAt
  rw [hp.fourier,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hv
  let c : ℝ → ℂ := fun v => Complex.exp (↑(-2*π*v*(-x)) * Complex.I) * (symbol α t v : ℂ)
  have hc : Integrable c := by
    have hm : Measurable c := by unfold c symbol heat; fun_prop
    apply hi.mono' hm.aestronglyMeasurable
    apply Eventually.of_forall; intro v
    dsimp only [c]
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<symbol α t v from exp_pos _)]
  have hre : (∫ v, (c v).re)=p x := by
    have hr := congrArg Complex.re hv
    change (∫ v, c v).re=p x at hr
    exact (integral_re hc).trans hr
  have hcReal (v : ℝ) : (c v).re = (fun q => heat α t |q| * cos (q*x)) ((2*π)*v) := by
    simp only [c,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re,symbol]
    rw [show -2*π*v*(-x)=(2*π*v)*x by ring];ring
  have he (v : ℝ) : heat α t |v| * cos (v*x) = spatialX α t x |v| := by
    unfold spatialX; rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,neg_mul,cos_neg]
  rw [← hre]
  simp_rw [hcReal]
  rw [Measure.integral_comp_mul_left (fun q => heat α t |q| * cos (q*x)) (2*π),smul_eq_mul,abs_of_pos (inv_pos.mpr (by positivity : 0<2*π))]
  simp_rw [he]
  rw [integral_comp_abs,px]
  field_simp

theorem px_even (α t x : ℝ) : px α t (-x)=px α t x := by
  unfold px spatialX
  simp only [mul_neg,cos_neg]

theorem profile_is_true_cdf {α t : ℝ} (ha : 0<α) (ht : 0<t) {p : ℝ → ℝ} (hp : IsStableDensity α t p) (x : ℝ) :
    (∫ y in Iic x, p y) = profile α t x := by
  have he (y : ℝ) : p (-y) = p y := by simpa only [stable_density_eq_px ha ht hp] using px_even α t y
  have hh : (∫ y in Iic (0:ℝ), p y) = ∫ y in Ioi 0, p y := by
    have := integral_comp_neg_Iic 0 p
    simpa only [he,neg_zero] using this
  have hm := intervalIntegral.integral_Iic_add_Ioi (b:=(0:ℝ)) hp.integ.integrableOn hp.integ.integrableOn
  rw [hp.mass,← hh] at hm
  have hleft := intervalIntegral.integral_Iic_sub_Iic (a:=(0:ℝ)) (b:=x) hp.integ.integrableOn hp.integ.integrableOn
  have hd : ∀ y ∈ uIcc (0:ℝ) x, HasDerivAt (profile α t) (p y) y := by
    intro y _;rw [stable_density_eq_px ha ht hp];exact profile_deriv_x ha ht y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hp.integ.intervalIntegrable] at hleft
  have hz : profile α t 0 = 1/2 := by simp [profile,wave]
  linarith

def convolution (p f : ℝ → ℝ) (x : ℝ) := ∫ y, p y*f (x-y)
def halfLine (b y : ℝ) : ℝ := if b ≤ y then 1 else 0

theorem stable_halfLine {α t : ℝ} (ha : 0<α) (ht : 0<t) {p : ℝ → ℝ} (hp : IsStableDensity α t p) (b x : ℝ) :
    convolution p (halfLine b) x = profile α t (x-b) := by
  rw [← profile_is_true_cdf ha ht hp (x-b),← integral_indicator measurableSet_Iic]
  apply integral_congr_ae; apply Eventually.of_forall; intro y
  change p y * (if b ≤ x-y then 1 else 0) = (Iic (x-b)).indicator p y
  by_cases h : b ≤ x-y
  · rw [ite_eq_left h,mul_one,Set.indicator_of_mem (show y ∈ Iic (x-b) by change y≤x-b;linarith)]
  · rw [ite_eq_right h,mul_zero,Set.indicator_of_notMem (show y ∉ Iic (x-b) by change ¬ y≤x-b;linarith)]
end StableMaximal
