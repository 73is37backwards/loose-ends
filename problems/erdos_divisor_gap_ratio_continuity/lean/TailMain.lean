module

public import problems.erdos_divisor_gap_ratio_continuity.lean.TailArithmetic
public import problems.tenenbaum_occupancy_linear_upper.lean.Main

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace GapRatio
noncomputable section
open Occupancy

/-- Linear upper-end tail for the powered consecutive-divisor mean.
The comparison constants may depend on the fixed positive power r. -/
theorem powered_ratio_upperTail_linear (r:ℝ) (hr:0<r)
    (hStop:StoppedApprox (meanDivisorRatio r)) (hSmall:SmallRatioBound upperDyadicRatio)
    (hQ:MertensRecipQuant) :
    ∃ T:ℝ→ℝ, Continuous T ∧ (∀z,Tendsto (ratioUpperTailCount r z) atTop (𝓝 (T z))) ∧
      ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀z:ℝ,0<z→z<1→c*z≤T z ∧ T z≤C*z := by
  obtain ⟨c,hc,hl⟩:=occupancyLaw_linear_lower primeEnumeration hQ
  obtain ⟨C,hC,hu⟩:=occupancyLaw_linear_upper primeEnumeration hQ
  exact powered_ratio_upperTail_linear_of_occupancy r hr hStop hSmall
    ⟨c,C,hc,hC,fun z hz hz1=>⟨hl z hz hz1,hu z hz⟩⟩

end
end GapRatio

#print axioms GapRatio.powered_ratio_upperTail_linear

