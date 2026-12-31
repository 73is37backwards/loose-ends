module
public import problems.dense_cyclic_sums.lean.RoundingMain

@[expose] public section

noncomputable section

namespace DenseCyclicSums

/-- The complete density-to-integral-near-perfect theorem. All cyclic-specific
and high-multiplicity steps are kernel-checked; the only explicit external
facts are general finite LP duality and Kahn's fractional matching theorem. -/
theorem nearPerfectDensity_proved (LP : GlobalFractionalDuality) (Kahn : GenericKahn)
    (ε ξ : ℝ) (hε : 0<ε) (hξ : 0<ξ) : NearPerfectDensity ε ξ :=
  nearPerfectDensity_of_rounding LP hε (round_fractional Kahn (4/ε+1) ξ (by positivity) hξ)

end DenseCyclicSums
