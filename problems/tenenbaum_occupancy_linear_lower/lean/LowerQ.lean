module

public import problems.tenenbaum_occupancy_linear_lower.lean.LowerGood
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerConcretePotential

@[expose] public section
namespace Occupancy
open Finset ErdosHall
noncomputable section

theorem tilted_good_cross (hM:MertensRecipQuant) :
    ∃ L:ℝ,0≤L ∧ ∀ B>Real.log 2,∃ T:ℕ,
      (1/4:ℝ)≤eventProb (goodCross (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B L T) := by
  obtain ⟨C,hC,hmean⟩:=tilted_mean hM
  exact tilted_good_cross_of_controls C (tiltPotentialConstant C) hC
    (tiltPotentialConstant_nonneg hC) hmean
    (fun T B r=>tilt_band_potential C hC hmean T B (Real.log 2) (Real.log_nonneg (by norm_num)) r)
    (fun T B L j k r _=>tilt_crossPiece_bound C hC hmean T B (Real.log 2) L j k r)

#print axioms tilted_good_cross
end
end Occupancy

