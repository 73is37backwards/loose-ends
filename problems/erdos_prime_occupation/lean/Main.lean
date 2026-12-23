module

public import problems.erdos_prime_occupation.lean.ModelMain
public import problems.erdos_prime_occupation.lean.ArithmeticCombined

@[expose] public section
namespace PrimeOccupation
open Occupancy

/-- The limiting distribution of the width-one prime-factor occupation count
asked for in Erdős (1979), equation (4), with only published analytic inputs. -/
theorem erdos_prime_occupation_half_normal
    (hM : MertensRecipQuant) (hL : AuldNeammaneeLocal)
    (hTV : KubiliusMaskTV) : HalfNormalOccupationLaw :=
  halfNormalOccupation_of_model hTV (modelHalfNormal hM hL)

end PrimeOccupation
#print axioms PrimeOccupation.erdos_prime_occupation_half_normal
