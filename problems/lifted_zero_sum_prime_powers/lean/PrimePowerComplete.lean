module

public import Mathlib.Algebra.Field.ZMod
public import problems.lifted_zero_sum_prime_powers.lean.PrimePowerMain
public import problems.lifted_zero_sum_prime_powers.lean.PrimeCoeffVanishing

@[expose] public section

namespace PrimeLift

/-- Sharp upper bound on the length of any bad admissible sequence modulo a prime power. -/
theorem primePower_bad_bound {p e m r : ℕ} [Fact p.Prime] (he : 0<e)
    (A : Fin m → Fin r → ℤ) (hbad : Bad (p:=p^e) A) :
    m ≤ 2*r*(p^e-1) := by
  have hp : 1<p := (Fact.out : p.Prime).one_lt
  exact bad_bound_of_vanishing (p:=p) (Nat.one_lt_pow (Nat.ne_of_gt he) hp) A hbad
    (primePower_vanishing (p:=p) (e:=e))

end PrimeLift
