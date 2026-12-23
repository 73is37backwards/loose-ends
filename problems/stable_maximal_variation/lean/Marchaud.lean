module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

@[expose] public section


set_option warningAsError true
open MeasureTheory Set Real Filter
noncomputable section
namespace StableMaximal

def remE (q : ℝ) : ℝ := Real.exp (-q)-1+q
def weight (β s : ℝ) : ℝ := s^(-1-β)
def base (β s : ℝ) : ℝ := remE s*weight β s
def constant (β : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), base β s

theorem remE_nonneg (q : ℝ) : 0 ≤ remE q := by
  unfold remE; linarith [Real.one_sub_le_exp_neg q]
theorem remE_pos {q : ℝ} (hq : 0 < q) : 0 < remE q := by
  unfold remE; linarith [Real.one_sub_lt_exp_neg hq.ne']
theorem remE_small {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) : remE q ≤ q^2 := by
  have hh := Real.abs_exp_sub_one_sub_id_le (x := -q) (by rwa [abs_neg,abs_of_nonneg hq])
  unfold remE; linarith [le_abs_self (Real.exp (-q)-1-(-q))]
theorem remE_large {q : ℝ} (hq : 0 ≤ q) : remE q ≤ q := by
  unfold remE; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)]

theorem base_integrable {β : ℝ} (h1 : 1 < β) (h2 : β < 2) :
    IntegrableOn (base β) (Ioi 0) := by
  have hm : Measurable (base β) := by unfold base remE weight; fun_prop
  have hf0 : IntegrableOn (base β) (Ioo 0 1) := by
    have hg : IntegrableOn (fun s : ℝ => s^(1-β)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by linarith)
    apply hg.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hp : 0 ≤ weight β s := Real.rpow_nonneg hs.1.le _
    rw [base,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (remE_nonneg s) hp)]
    calc remE s * weight β s ≤ s^2*weight β s := mul_le_mul_of_nonneg_right (remE_small hs.1.le hs.2.le) hp
         _ = s^(1-β) := by
           rw [weight,← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; norm_num; ring_nf
  have hfl : IntegrableOn (base β) (Ioi 1) := by
    have hg : IntegrableOn (fun s : ℝ => s^(-β)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    apply hg.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hp : 0 ≤ weight β s := Real.rpow_nonneg hs0.le _
    rw [base,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (remE_nonneg s) hp)]
    calc remE s*weight β s ≤ s*weight β s := mul_le_mul_of_nonneg_right (remE_large hs0.le) hp
         _ = s^(-β) := by
           unfold weight
           calc s*s^(-1-β) = s^(1:ℝ)*s^(-1-β) := by rw [Real.rpow_one]
                _ = s^(-β) := by rw [← Real.rpow_add hs0]; congr 1;ring
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0:ℝ)) (b := 1) (by norm_num)]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr hf0).union hfl

theorem constant_pos {β : ℝ} (h1 : 1 < β) (h2 : β < 2) : 0 < constant β := by
  have hp (s : ℝ) (hs : 0 < s) : 0 < base β s :=
    mul_pos (remE_pos hs) (Real.rpow_pos_of_pos hs _)
  have he : Function.support (base β) ∩ Ioi 0 = Ioi 0 := by
    apply Set.inter_eq_self_of_subset_right; intro x hx; exact (hp _ hx).ne'
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (base_integrable h1 h2)).mpr
  · rw [he, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact (hp s hs).le

theorem compensated_multiplier {β lam : ℝ} (hlam : 0 < lam) :
    (∫ s in Ioi (0:ℝ), remE (lam*s)*weight β s) = constant β * lam^β := by
  have hc : lam^(1+β)*lam^(-1-β)=1 := by rw [← Real.rpow_add hlam]; ring_nf; simp
  have hm : ∀ s ∈ Ioi (0:ℝ), remE (lam*s)*weight β s = lam^(1+β)*base β (lam*s) := by
    intro s hs
    unfold base weight
    rw [Real.mul_rpow hlam.le (le_of_lt hs)]
    calc _ = (lam^(1+β)*lam^(-1-β))*(remE (lam*s)*s^(-1-β)) := by rw [hc,one_mul]
         _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hm,integral_const_mul,
      integral_comp_mul_left_Ioi (base β) 0 hlam, mul_zero,smul_eq_mul]
  change lam^(1+β)*(lam⁻¹*constant β) = _
  rw [Real.rpow_add hlam,Real.rpow_one]; field_simp

theorem stable_frequency (k α : ℝ) (hk : 0 < k) (ha : 0 < α) :
    (k^α)^((2:ℝ)/α) = k^2 := by
  rw [← Real.rpow_mul hk.le]; have h : α*(2/α) = 2 := by field_simp
  rw [h]; norm_num

/-- This is the correct future-time generator sign. The identity hcurv
connects it to the spatial second derivative. -/
theorem curvature_at_temporal_peak {β c X t : ℝ} {u : ℝ → ℝ}
    (hc : 0 < c) (hmax : ∀ s > 0, u (t+s) ≤ u t)
    (hcurv : -c*X = ∫ s in Ioi (0:ℝ), (u (t+s)-u t)*weight β s) : 0 ≤ X := by
  have hn : (∫ s in Ioi (0:ℝ), (u (t+s)-u t)*weight β s) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax s hs)) (Real.rpow_nonneg (le_of_lt hs) _)
  nlinarith
end StableMaximal
