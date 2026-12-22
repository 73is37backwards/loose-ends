module

public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeCore
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic

@[expose] public section
open MeasureTheory
namespace GapRatio
noncomputable section

/-- Complement of the mean powered consecutive divisor ratio. Dyadic
centers use rate r log 2, yielding the exact natural-log expression. -/
def ratioDeficit (r:ℝ) (n:ℕ) : ℝ :=
  (r*Real.log 2)*(∫ x,envelope (r*Real.log 2) (Occupancy.divisorCenters n) x)/(n.divisors.card:ℝ)

theorem ratioRate_pos (r:ℝ) (hr:0<r) : 0<r*Real.log 2 :=
  mul_pos hr (Real.log_pos (by norm_num))

theorem ratioDeficit_nonneg (r:ℝ) (hr:0<r) (n:ℕ) : 0≤ratioDeficit r n := by
  unfold ratioDeficit
  exact div_nonneg (mul_nonneg (ratioRate_pos r hr).le (integral_nonneg (envelope_nonneg _ _))) (by positivity)

end
end GapRatio

