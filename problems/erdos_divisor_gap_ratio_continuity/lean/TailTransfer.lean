module

public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeUpper
public import problems.erdos_divisor_gap_ratio_continuity.lean.Main

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace GapRatio
noncomputable section
open Occupancy

def ratioLowerConst (r:ℝ) : ℝ := r*Real.log 2*Real.exp (-(r*Real.log 2))
def ratioUpperConst (r:ℝ) : ℝ := max 1 (r*Real.log 2)

theorem ratioLowerConst_pos (r:ℝ) (hr:0<r) : 0<ratioLowerConst r :=
  mul_pos (ratioRate_pos r hr) (Real.exp_pos _)

theorem ratioUpperConst_ge_one (r:ℝ) : 1≤ratioUpperConst r := le_max_left _ _

theorem limitStat_ratio_compare (r:ℝ) (hr:0<r) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    ratioLowerConst r*limitOccupancy e v ≤ limitStat (ratioDeficit r) e v ∧
      limitStat (ratioDeficit r) e v ≤ ratioUpperConst r*limitOccupancy e v := by
  have H := cutoffStat_tendsto (ratioDeficit r) (ratioDeficit_nonneg r hr)
    (ratioDeficit_dvd_anti r hr) e v
  constructor
  · apply le_of_tendsto_of_tendsto (show Tendsto (fun y=>ratioLowerConst r*cutoffOccupancy e y v) atTop
      (𝓝 (ratioLowerConst r*limitOccupancy e v)) from tendsto_const_nhds.mul (cutoffOccupancy_tendsto e v)) H
    exact Eventually.of_forall (fun y=>dyadic_envelope_lower r hr (cutoffModel e y v))
  · apply le_of_tendsto_of_tendsto H (show Tendsto (fun y=>ratioUpperConst r*cutoffOccupancy e y v) atTop
      (𝓝 (ratioUpperConst r*limitOccupancy e v)) from tendsto_const_nhds.mul (cutoffOccupancy_tendsto e v))
    exact Eventually.of_forall (fun y=>ratioDeficit_le_scaled_occupancy r hr (cutoffModel e y v))

theorem cdf_ratio_compare (r:ℝ) (hr:0<r) (e:ℕ≃Nat.Primes) (z:ℝ) :
    cdf (occupancyLaw e) (z/ratioUpperConst r) ≤ cdf (statLaw (ratioDeficit r) e) z ∧
      cdf (statLaw (ratioDeficit r) e) z ≤ cdf (occupancyLaw e) (z/ratioLowerConst r) := by
  have hu : 0<ratioUpperConst r := (by norm_num : (0:ℝ)<1).trans_le (ratioUpperConst_ge_one r)
  have hl := ratioLowerConst_pos r hr
  simp only [cdf_eq_real,measureReal_def,statLaw,occupancyLaw,
    Measure.map_apply (limitStat_measurable _ _) measurableSet_Iic,
    Measure.map_apply (limitOccupancy_measurable _) measurableSet_Iic]
  constructor
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro v hv
    change limitOccupancy e v≤z/ratioUpperConst r at hv
    change limitStat (ratioDeficit r) e v≤z
    have H := (limitStat_ratio_compare r hr e v).2
    exact H.trans (by rw [mul_comm];exact (le_div_iff₀ hu).mp hv)
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro v hv
    change limitStat (ratioDeficit r) e v≤z at hv
    change limitOccupancy e v≤z/ratioLowerConst r
    apply (le_div_iff₀ hl).mpr
    rw [mul_comm]
    exact (limitStat_ratio_compare r hr e v).1.trans hv

theorem ratioDeficitLaw_linear_order (r:ℝ) (hr:0<r) (e:ℕ≃Nat.Primes)
    (h:∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ z:ℝ,0<z→z<1→
      c*z≤cdf (occupancyLaw e) z ∧ cdf (occupancyLaw e) z≤C*z) :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀z:ℝ,0<z→z<1→
      c*z≤cdf (statLaw (ratioDeficit r) e) z ∧ cdf (statLaw (ratioDeficit r) e) z≤C*z := by
  obtain ⟨c,C,hc,hC,h⟩:=h
  have hl:=ratioLowerConst_pos r hr
  have hu:=ratioUpperConst_ge_one r
  have hup : 0<ratioUpperConst r := by linarith
  refine ⟨c/ratioUpperConst r,(max 1 C)/ratioLowerConst r,by positivity,by positivity,?_⟩
  intro z hz hz1
  obtain ⟨hlo,hup'⟩:=cdf_ratio_compare r hr e z
  constructor
  · have hsmall : z/ratioUpperConst r<1 := (div_lt_iff₀ hup).mpr (by linarith)
    calc
      c/ratioUpperConst r*z = c*(z/ratioUpperConst r) := by ring
      _ ≤ cdf (occupancyLaw e) (z/ratioUpperConst r) := (h _ (div_pos hz hup) hsmall).1
      _ ≤ _ := hlo
  · by_cases hsmall:z/ratioLowerConst r<1
    · have H := (h _ (div_pos hz hl) hsmall).2
      calc
        _ ≤ cdf (occupancyLaw e) (z/ratioLowerConst r) := hup'
        _ ≤ C*(z/ratioLowerConst r) := H
        _ ≤ max 1 C*(z/ratioLowerConst r) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = _ := by ring
    · have H : 1≤z/ratioLowerConst r := le_of_not_gt hsmall
      exact (cdf_le_one _ _).trans (calc
        1 = 1*1 := by ring
        _ ≤ max 1 C*(z/ratioLowerConst r) := mul_le_mul (le_max_left _ _) H (by norm_num) (by positivity)
        _ = max 1 C/ratioLowerConst r*z := by ring)

end
end GapRatio

#print axioms GapRatio.ratioDeficitLaw_linear_order

