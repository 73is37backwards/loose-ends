module

public import problems.erdos_gpf_exponent_irrationality.lean.MeanAnalytic
public import problems.erdos_gpf_exponent_irrationality.lean.TotalMean
public import problems.erdos_gpf_exponent_irrationality.lean.Support

@[expose] public section

noncomputable section

namespace ErdosGPF
open Filter
open scoped Topology

theorem coeff_mean_AP (hP : PrimeEstimates) {M r : ℕ} (hM : 0<M) (hr : r<M) :
    Tendsto (fun X : ℕ => (coeffSumAP M r X : ℝ)/X) atTop (𝓝 ((M:ℝ)⁻¹)) := by
  have h := (ap_diff_tendsto_zero hP hM hr).add ((total_mean hP).div_const (M:ℝ))
  simp only [zero_add,one_div] at h
  apply h.congr'
  exact Eventually.of_forall fun X => by simp only [coeffSumAP_eq_inputAP]; ring

end ErdosGPF
