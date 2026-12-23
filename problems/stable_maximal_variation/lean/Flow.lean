module

public import problems.stable_maximal_variation.lean.Profile
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace StableMaximal

def future (u : ℝ → ℝ) (ut t β s : ℝ) := (u (t+s)-u t-s*ut)*weight β s

theorem freq_to_future {α t s : ℝ} (ha : 0 < α) (ht : 0 < t) (hs : 0 < s) (β z : ℝ) :
    future (fun w => profile α w z) (pt α t z) t β s =
       π⁻¹*(∫ k, mixFreq α β t z k s ∂posVol) := by
  have hh (k : ℝ) : mixFreq α β t z k s =
      (wave α (t+s) z k-wave α t z k-s*temporal α t z k)*weight β s := by
    have he : heat α (t+s) k = heat α t k * exp (-(k^α*s)) := by
      unfold heat
      rw [← Real.exp_add]; congr 1;ring
    unfold mixFreq temporal
    simp only [wave,he,remE]; ring
  simp_rw [hh]
  have hi : Integrable (fun k => wave α (t+s) z k-wave α t z k) posVol := (wave_integrable ha (add_pos ht hs) z).sub (wave_integrable ha ht z)
  rw [integral_mul_const,
      integral_sub hi
                  ((temporal_integrable ha ht z).const_mul s),
      integral_sub (wave_integrable ha (add_pos ht hs) z) (wave_integrable ha ht z),integral_const_mul]
  unfold future profile pt
  ring

theorem profile_future_integrable {α t : ℝ} (ha1 : 1 < α) (ha2 : α < 2) (ht : 0 < t) (z : ℝ) :
    Integrable (future (fun w => profile α w z) (pt α t z) t (2/α)) posVol := by
  have h := (mix_integrable ha1 ha2 ht z).integral_prod_right
  apply (h.const_mul π⁻¹).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  exact (freq_to_future (by linarith : 0 < α) ht hs _ z).symm

theorem profile_curvature_identity {α t : ℝ} (ha1 : 1 < α) (ha2 : α < 2) (ht : 0 < t) (z : ℝ) :
    -constant (2/α)*pxx α t z = ∫ s, future (fun w => profile α w z) (pt α t z) t (2/α) s ∂posVol := by
  have hm : ∀ᵐ s ∂posVol, future (fun w => profile α w z) (pt α t z) t (2/α) s =
           π⁻¹*(∫ k, mixFreq α (2/α) t z k s ∂posVol) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact freq_to_future (by linarith) ht hs _ z
  rw [integral_congr_ae hm,integral_const_mul,compensated_fubini ha1 ha2 ht z,pxx]
  ring

structure CurvatureFlow (α : ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) : Prop where
  dx : ∀ t > 0, ∀ x, HasDerivAt (u t) (ux t x) x
  dxx : ∀ t > 0, ∀ x, HasDerivAt (ux t) (uxx t x) x
  dt : ∀ t > 0, ∀ x, HasDerivAt (fun w => u w x) (ut t x) t
  integ : ∀ t > 0, ∀ x, Integrable (future (fun w => u w x) (ut t x) t (2/α)) posVol
  identity : ∀ t > 0, ∀ x, -constant (2/α)*uxx t x = ∫ s, future (fun w => u w x) (ut t x) t (2/α) s ∂posVol

theorem shifted_profile_isFlow {α : ℝ} (ha1 : 1 < α) (ha2 : α < 2) (b : ℝ) :
    CurvatureFlow α (fun t x => profile α t (x-b)) (fun t x => px α t (x-b))
          (fun t x => pxx α t (x-b)) (fun t x => pt α t (x-b)) := by
  have ha : 0 < α := by linarith
  constructor
  · intro t ht x
    simpa [Function.comp_def] using (profile_deriv_x ha ht (x-b)).comp x ((hasDerivAt_id x).sub_const b)
  · intro t ht x
    simpa [Function.comp_def] using (profile_deriv_xx ha ht (x-b)).comp x ((hasDerivAt_id x).sub_const b)
  · exact fun _ ht x => profile_deriv_t ha ht (x-b)
  · exact fun _ ht x => profile_future_integrable ha1 ha2 ht (x-b)
  · exact fun _ ht x => profile_curvature_identity ha1 ha2 ht (x-b)

theorem const_flow (α a : ℝ) : CurvatureFlow α (fun _ _ => a) 0 0 0 := by
  constructor
  · exact fun _ _ x => hasDerivAt_const x a
  · exact fun _ _ x => hasDerivAt_const x 0
  · exact fun t _ _ => hasDerivAt_const t a
  · intro t _ x; change Integrable (fun s => (a-a-s*0)*weight (2/α) s) posVol; simp
  · intro t _ x; simp [future]

theorem add_scaled_flow {α : ℝ} {u ux uxx ut v vx vxx vt : ℝ → ℝ → ℝ}
    (hu : CurvatureFlow α u ux uxx ut) (hv : CurvatureFlow α v vx vxx vt) (c : ℝ) :
    CurvatureFlow α (fun t x => u t x+c*v t x) (fun t x => ux t x+c*vx t x)
             (fun t x => uxx t x+c*vxx t x) (fun t x => ut t x+c*vt t x) := by
  have fac (t x s : ℝ) : future (fun w => u w x+c*v w x) (ut t x+c*vt t x) t (2/α) s =
       future (fun w => u w x) (ut t x) t (2/α) s+c*future (fun w => v w x) (vt t x) t (2/α) s := by unfold future;ring
  constructor
  · exact fun t ht x => (hu.dx t ht x).add ((hv.dx t ht x).const_mul c)
  · exact fun t ht x => (hu.dxx t ht x).add ((hv.dxx t ht x).const_mul c)
  · exact fun t ht x => (hu.dt t ht x).add ((hv.dt t ht x).const_mul c)
  · intro t ht x
    change Integrable (fun s => future (fun w => u w x+c*v w x) (ut t x+c*vt t x) t (2/α) s) posVol
    simp_rw [fac]; exact (hu.integ t ht x).add ((hv.integ t ht x).const_mul c)
  · intro t ht x; simp_rw [fac]; rw [integral_add (hu.integ t ht x) ((hv.integ t ht x).const_mul c),integral_const_mul,
          ← hu.identity t ht x,← hv.identity t ht x];ring

theorem flow_temporal_peak {α : ℝ} (ha1 : 1 < α) (ha2 : α < 2)
    {u ux uxx ut : ℝ → ℝ → ℝ} (hu : CurvatureFlow α u ux uxx ut)
    {t x : ℝ} (ht : 0 < t) (hm : ∀ w > 0, u w x ≤ u t x) : 0 ≤ uxx t x := by
  have ha : 0 < α := by linarith
  have hp : IsLocalMax (fun w => u w x) t := by
    filter_upwards [Ioi_mem_nhds ht] with w hw
    exact hm w hw
  have hzero := hp.hasDerivAt_eq_zero (hu.dt t ht x)
  have h1 : 1 < 2/α := (lt_div_iff₀ ha).mpr (by linarith)
  have h2 : 2/α < 2 := (div_lt_iff₀ ha).mpr (by linarith)
  apply curvature_at_temporal_peak (β:=2/α) (c:=constant (2/α)) (t:=t) (u:=fun w => u w x)
       (constant_pos h1 h2)
       (fun s hs => hm _ (add_pos ht hs))
  simpa only [future,hzero,mul_zero,sub_zero] using hu.identity t ht x

end StableMaximal
