module

public import problems.stable_maximal_variation.lean.Marchaud
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Real Filter
noncomputable section
namespace StableMaximal

abbrev posVol := (volume : Measure ℝ).restrict (Ioi 0)
def heat (α t k : ℝ) := exp (-t*k^α)
def wave (α t z k : ℝ) := heat α t k * sin (k*z) / k
def mixFreq (α β t z k s : ℝ) := wave α t z k * (remE (k^α*s)*weight β s)
def spatialXX (α t z k : ℝ) := -k * heat α t k * sin (k*z)
def temporal (α t z k : ℝ) := -(k^α) * wave α t z k

theorem scalar_integrable {β lam : ℝ} (h1 : 1 < β) (h2 : β < 2) (hl : 0 < lam) :
    Integrable (fun s => remE (lam*s)*weight β s) posVol := by
  have hb : IntegrableOn (fun s => base β (lam*s)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ _ hl).mpr (by simpa only [mul_zero] using base_integrable h1 h2)
  apply (hb.const_mul (lam^(1+β))).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  have hc : lam^(1+β)*lam^(-1-β)=1 := by rw [← Real.rpow_add hl]; ring_nf; simp
  unfold base weight
  rw [Real.mul_rpow hl.le (le_of_lt hs)]
  calc _ = (lam^(1+β)*lam^(-1-β))*(remE (lam*s)*s^(-1-β)) := by ring
       _ = _ := by rw [hc,one_mul]

theorem wave_abs_le {α t z k : ℝ} (hk : 0 < k) : |wave α t z k| ≤ heat α t k / k := by
  unfold wave heat
  rw [abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos hk]
  apply div_le_div_of_nonneg_right _ hk.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one (k*z)) (exp_pos (-t*k^α)).le

theorem wave_integrable {α t : ℝ} (ha : 0 < α) (ht : 0 < t) (z : ℝ) :
    Integrable (wave α t z) posVol := by
  have hg : Integrable (heat α t) posVol := by
    change IntegrableOn (fun k : ℝ => exp (-t*k^α)) (Ioi 0)
    simpa only [Real.rpow_zero,one_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=0) (by norm_num) ha ht
  have hm : Measurable (wave α t z) := by unfold wave heat; fun_prop
  apply (hg.const_mul |z|).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  rw [Real.norm_eq_abs,wave,abs_div,abs_mul,abs_of_pos (show 0 < heat α t k from exp_pos _), abs_of_pos hk']
  apply (div_le_iff₀ hk').mpr
  calc _ ≤ heat α t k * |k*z| := mul_le_mul_of_nonneg_left abs_sin_le_abs (exp_pos _).le
       _ = _ := by rw [abs_mul,abs_of_pos hk']; ring

theorem mix_integral_abs {α β t z k : ℝ} (hk : 0 < k) :
    (∫ s, ‖mixFreq α β t z k s‖ ∂posVol) = |wave α t z k| * (constant β*(k^α)^β) := by
  have h : ∀ᵐ s ∂posVol, ‖mixFreq α β t z k s‖ =
      |wave α t z k| * (remE (k^α*s)*weight β s) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    rw [mixFreq,weight,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (remE_nonneg _) (Real.rpow_nonneg (le_of_lt hs) _))]
  rw [integral_congr_ae h,integral_const_mul,compensated_multiplier (Real.rpow_pos_of_pos hk _)]

theorem mix_integrable {α t : ℝ} (ha1 : 1 < α) (ha2 : α < 2) (ht : 0 < t) (z : ℝ) :
    Integrable (Function.uncurry (mixFreq α (2/α) t z)) (posVol.prod posVol) := by
  have ha : 0 < α := by linarith
  have h1 : 1 < 2/α := (lt_div_iff₀ ha).mpr (by linarith)
  have h2 : 2/α < 2 := (div_lt_iff₀ ha).mpr (by linarith)
  have hc := (constant_pos h1 h2).le
  have hm : Measurable (Function.uncurry (mixFreq α (2/α) t z)) := by
    unfold Function.uncurry mixFreq wave heat remE weight; fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
    change Integrable (fun s => wave α t z k * (remE (k^α*s)*weight (2/α) s)) posVol
    exact (scalar_integrable h1 h2 (Real.rpow_pos_of_pos (show 0 < k from hk) α)).const_mul (wave α t z k)
  · have hg : Integrable (fun k => k*heat α t k) posVol := by
      change IntegrableOn (fun k : ℝ => k*exp (-t*k^α)) (Ioi 0)
      simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (by norm_num) ha ht
    apply (hg.const_mul (constant (2/α))).mono' (hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
    have hk' : 0 < k := hk
    change ‖∫ s, ‖mixFreq α (2/α) t z k s‖ ∂posVol‖ ≤ _
    rw [mix_integral_abs hk',stable_frequency _ _ hk' ha,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hc (sq_nonneg _)))]
    calc _ ≤ (heat α t k / k)*(constant (2/α)*k^2) :=
              mul_le_mul_of_nonneg_right (wave_abs_le hk') (mul_nonneg hc (sq_nonneg _))
         _ = _ := by field_simp

theorem compensated_fubini {α t : ℝ} (ha1 : 1 < α) (ha2 : α < 2) (ht : 0 < t) (z : ℝ) :
    (∫ s, ∫ k, mixFreq α (2/α) t z k s ∂posVol ∂posVol) =
      -(constant (2/α)) * (∫ k, spatialXX α t z k ∂posVol) := by
  have hsw := integral_integral_swap (mix_integrable ha1 ha2 ht z)
  rw [← hsw, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  unfold mixFreq
  rw [integral_const_mul,compensated_multiplier (Real.rpow_pos_of_pos hk' _),
      stable_frequency _ _ hk' (by linarith)]
  unfold wave spatialXX
  field_simp

end StableMaximal
