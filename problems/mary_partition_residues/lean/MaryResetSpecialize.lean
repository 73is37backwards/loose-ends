module

public import problems.mary_partition_residues.lean.MaryReset
public import problems.mary_partition_residues.lean.MaryPrefixPoly
public import problems.mary_partition_residues.lean.MaryBlock

@[expose] public section

namespace MaryReset
open Polynomial
noncomputable section

theorem polyZero_eq_T (m : ℕ) (p : Poly) :
    EvenAry.polyZero m p = T m (EvenAry.digitD m) (EvenAry.digitA m) p := by
  rw [EvenAry.polyZero,T,EvenAry.digitY_factor]

theorem iter_prefix {m : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m)) (t n : ℕ) :
    EvenAry.PolyPrefix B (m^n*t) =
      iter m (EvenAry.digitD m) (EvenAry.digitA m) n (EvenAry.PolyPrefix B t) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [pow_succ', mul_assoc, EvenAry.polyPrefix_zero hm hstep,polyZero_eq_T,ih,iter]

theorem prefix_reset {m d K E : ℕ} {B : ℕ → ℕ}
    (hm : 2≤m) (hd : 0<d) (hodd : Odd d) (hE : 1≤E)
    (hpow : d∣m^E) (hK : d∣m^(K+2))
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m)) (t : ℕ) :
    Near (K+1) d (EvenAry.PolyPrefix B (m^((K+1)*E)*t)) := by
  rw [iter_prefix hm hstep]
  let p := d.gcd m
  have hp : p∣m := Nat.gcd_dvd_right d m
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.gcd_dvd_left d m)
  have hg : p∣EvenAry.tri m := Mary.odd_dvd_tri hpodd hp
  have hpd : d∣p^E := gcd_pow_dvd m d E (by omega) (by omega) hE hpow
  apply iter_reset (p:=(p:ℤ))
  · exact EvenAry.digitD_coeff_zero m
  · exact_mod_cast hK
  · exact_mod_cast hp
  · rw [EvenAry.digitA_coeff_zero]; exact_mod_cast hg
  · exact_mod_cast hpd

end
end MaryReset
