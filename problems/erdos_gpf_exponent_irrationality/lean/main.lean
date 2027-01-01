module

public import problems.erdos_gpf_exponent_irrationality.lean.Assembly
public import problems.erdos_gpf_exponent_irrationality.lean.Arithmetic
public import problems.erdos_gpf_exponent_irrationality.lean.Support
public import problems.erdos_gpf_exponent_irrationality.lean.Doubles

@[expose] public section

namespace ErdosGPF

/-- Erdős, *On the irrationality of certain series* (1957), p. 212,
the last of the three shifted-exponent series. The classical prime estimates
and the published joint natural-density Dickman theorem are explicit premises.
Mathlib's greatest-prime-factor convention at 1 is 1. -/
theorem erdos_1957_gpf_exponent (hP : PrimeEstimates) (hD : JointDickmanPremises)
    (t : ℕ) (ht : 2 ≤ t) :
    Irrational (∑' n : ℕ, ((t:ℝ)^(n+1+(n+1).maxPrimeFac))⁻¹) := by
  change Irrational (series t)
  exact shifted_gpf_irrational_of_distribution t ht
    (fun M r hM hr => coeff_mean_AP hP hM hr)
    (fun M r hM hr => support_density hP M r hM hr)
    (double_density_of_joint_dickman hP hD)

end ErdosGPF
