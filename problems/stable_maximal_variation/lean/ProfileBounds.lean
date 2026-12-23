module

public import problems.stable_maximal_variation.lean.Profile
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace StableMaximal

theorem heat_antitone_time {α w t k : ℝ} (hk : 0<k) (hw : t≤w) : heat α w k ≤ heat α t k :=
  Real.exp_le_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hk α])

theorem profile_tends_half {α : ℝ} (ha : 0<α) (z : ℝ) :
    Tendsto (fun t => profile α t z) atTop (𝓝 (1/2)) := by
  have hm (t : ℝ) : Measurable (wave α t z) := by unfold wave heat;fun_prop
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=posVol)
    (F:=fun t k => wave α t z k) (f:=fun _ => 0) (fun k : ℝ => |z| * heat α 1 k)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
        have hk' : 0<k := hk
        rw [wave,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (show 0<heat α t k from exp_pos _),abs_of_pos hk']
        apply (div_le_iff₀ hk').mpr
        calc _ ≤ heat α 1 k * |k*z| := mul_le_mul (heat_antitone_time hk' ht) abs_sin_le_abs (abs_nonneg _) (exp_pos _).le
             _ = _ := by rw [abs_mul,abs_of_pos hk'];ring)
    ((heat_integrable ha zero_lt_one).const_mul |z|)
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
        have hk' : 0<k := hk
        have hg := Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((tendsto_mul_const_atTop_of_pos (Real.rpow_pos_of_pos hk' α)).mpr tendsto_id)
        simpa [wave,heat,Function.comp_def] using (hg.mul_const (sin (k*z))).div_const k)
  simpa only [profile,integral_zero,mul_zero,add_zero] using (tendsto_const_nhds (x:=(1/2:ℝ))).add (h.const_mul π⁻¹)

theorem profile_px_bound {α a t : ℝ} (ha : 0<α) (ha0 : 0<a) (hat : a≤t) (x : ℝ) :
    |px α t x|≤π⁻¹*(∫ k, heat α a k ∂posVol) := by
  rw [px,abs_mul,abs_of_pos (inv_pos.mpr pi_pos),← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr pi_pos).le
  apply norm_integral_le_of_norm_le (heat_integrable ha ha0)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
  rw [spatialX,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<heat α t k from exp_pos _)]
  simpa only [mul_one] using mul_le_mul (heat_antitone_time hk hat) (abs_cos_le_one (k*x)) (abs_nonneg _) (show 0≤heat α a k from (exp_pos _).le)

end StableMaximal
