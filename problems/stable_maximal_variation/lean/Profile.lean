module

public import problems.stable_maximal_variation.lean.Frequency
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace StableMaximal

def spatialX (α t z k : ℝ) := heat α t k * cos (k*z)
def profile (α t z : ℝ) := 1/2+π⁻¹*(∫ k, wave α t z k ∂posVol)
def px (α t z : ℝ) := π⁻¹*(∫ k, spatialX α t z k ∂posVol)
def pxx (α t z : ℝ) := π⁻¹*(∫ k, spatialXX α t z k ∂posVol)
def pt (α t z : ℝ) := π⁻¹*(∫ k, temporal α t z k ∂posVol)

theorem heat_integrable {α t : ℝ} (ha : 0 < α) (ht : 0 < t) :
    Integrable (heat α t) posVol := by
  change IntegrableOn (fun k : ℝ => exp (-t*k^α)) (Ioi 0)
  simpa only [Real.rpow_zero,one_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=0) (by norm_num) ha ht

theorem wave_deriv_x (α t z : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y => wave α t y k) (spatialX α t z k) z := by
  have hh := ((((hasDerivAt_id z).const_mul k).sin).const_mul (heat α t k)).div_const k
  convert hh using 1
  · rfl
  unfold spatialX
  simp only [id_eq,mul_one]; field_simp

theorem wave_deriv_xx (α t z k : ℝ) :
    HasDerivAt (fun y => spatialX α t y k) (spatialXX α t z k) z := by
  have hh := (((hasDerivAt_id z).const_mul k).cos).const_mul (heat α t k)
  convert hh using 1
  · rfl
  unfold spatialXX
  simp; ring

theorem wave_deriv_t (α t z k : ℝ) :
    HasDerivAt (fun y => wave α y z k) (temporal α t z k) t := by
  have hh := (((((hasDerivAt_id t).neg).mul_const (k^α)).exp).mul_const (sin (k*z))).div_const k
  convert hh using 1
  · rfl
  unfold temporal wave heat
  simp; ring

theorem profile_deriv_x {α t : ℝ} (ha : 0 < α) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (profile α t) (px α t z) z := by
  have hm (w : ℝ) : Measurable (wave α t w) := by unfold wave heat; fun_prop
  have hd (w : ℝ) : Measurable (spatialX α t w) := by unfold spatialX heat; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=posVol) (F:=fun y => wave α t y) (F':=fun y => spatialX α t y) (x₀:=z)
    (bound:=heat α t) (s:=univ) (univ_mem)
    (.of_forall fun w => (hm w).aestronglyMeasurable) (wave_integrable ha ht z)
    (hd z).aestronglyMeasurable
    (.of_forall fun k w _ => by
      rw [spatialX,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<heat α t k from exp_pos _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (k*w)) (show 0≤heat α t k from (exp_pos _).le))
    (heat_integrable ha ht)
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
        exact fun w _ => wave_deriv_x α t w hk)
  exact (h.2.const_mul π⁻¹).const_add (1/2:ℝ)

theorem spatialX_integrable {α t : ℝ} (ha : 0 < α) (ht : 0 < t) (z : ℝ) :
    Integrable (spatialX α t z) posVol := by
  have hm : Measurable (spatialX α t z) := by unfold spatialX heat; fun_prop
  apply (heat_integrable ha ht).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall; intro k
  rw [spatialX,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<heat α t k from exp_pos _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (k*z)) (show 0≤heat α t k from (exp_pos _).le)

theorem profile_deriv_xx {α t : ℝ} (ha : 0 < α) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (px α t) (pxx α t z) z := by
  have hm (w : ℝ) : Measurable (spatialX α t w) := by unfold spatialX heat; fun_prop
  have hd (w : ℝ) : Measurable (spatialXX α t w) := by unfold spatialXX heat; fun_prop
  have hg : Integrable (fun k => k*heat α t k) posVol := by
    change IntegrableOn (fun k : ℝ => k*exp (-t*k^α)) (Ioi 0)
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (by norm_num) ha ht
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=posVol) (F:=fun y => spatialX α t y) (F':=fun y => spatialXX α t y) (x₀:=z)
    (bound:=fun k => k*heat α t k) (s:=univ) (univ_mem)
    (.of_forall fun w => (hm w).aestronglyMeasurable) (spatialX_integrable ha ht z)
    (hd z).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
        intro w _
        have hk' : 0<k := hk
        rw [spatialXX,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos hk',
            abs_of_pos (show 0<heat α t k from exp_pos _)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sin_le_one (k*w)) (mul_nonneg hk'.le (show 0≤heat α t k from (exp_pos _).le)))
    hg (.of_forall fun k w _ => wave_deriv_xx α t w k)
  exact h.2.const_mul π⁻¹

theorem temporal_bound {α t w z k : ℝ} (hk : 0 < k) (hw : t ≤ w) :
    ‖temporal α w z k‖ ≤ k^(α-1)*heat α t k := by
  have h1 : (k^α)/k = k^(α-1) := by rw [Real.rpow_sub hk,Real.rpow_one]
  have h2 : heat α w k ≤ heat α t k := Real.exp_le_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hk α])
  rw [temporal,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Real.rpow_pos_of_pos hk α)]
  calc _ ≤ k^α*(heat α w k/k) := mul_le_mul_of_nonneg_left (wave_abs_le hk) (Real.rpow_pos_of_pos hk α).le
       _ = (k^α/k)*heat α w k := by ring
       _ ≤ _ := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hk _).le

theorem temporal_integrable {α t : ℝ} (ha : 0 < α) (ht : 0 < t) (z : ℝ) :
    Integrable (temporal α t z) posVol := by
  have hm : Measurable (temporal α t z) := by unfold temporal wave heat; fun_prop
  have hg : Integrable (fun k => k^(α-1)*heat α t k) posVol :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) ha ht
  apply hg.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
  exact temporal_bound hk le_rfl

theorem profile_deriv_t {α t : ℝ} (ha : 0 < α) (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun w => profile α w z) (pt α t z) t := by
  have hm (w : ℝ) : Measurable (wave α w z) := by unfold wave heat; fun_prop
  have hd (w : ℝ) : Measurable (temporal α w z) := by unfold temporal wave heat; fun_prop
  have hg : Integrable (fun k => k^(α-1)*heat α (t/2) k) posVol :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) ha (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=posVol) (F:=fun w => wave α w z) (F':=fun w => temporal α w z) (x₀:=t)
    (bound:=fun k => k^(α-1)*heat α (t/2) k) (s:=Ioi (t/2)) (Ioi_mem_nhds (by linarith))
    (.of_forall fun w => (hm w).aestronglyMeasurable) (wave_integrable ha ht z)
    (hd t).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with k hk
        exact fun w hw => temporal_bound hk (le_of_lt hw))
    hg (.of_forall fun k w _ => wave_deriv_t α w z k)
  exact (h.2.const_mul π⁻¹).const_add (1/2:ℝ)

end StableMaximal
