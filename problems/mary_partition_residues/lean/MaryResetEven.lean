module


public import problems.mary_partition_residues.lean.MaryResetIndex

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

/-- The factor h may be any common divisor of the base and the constant term of its digit polynomial. -/
theorem prefix_reset_general {m d K E h : ℕ} {B : ℕ → ℕ}
    (hm : 2≤m) (hd : 0<d) (hh : 0<h) (hE : 1≤E)
    (hhm : h∣m) (hht : h∣EvenAry.tri m)
    (hpow : d∣h^E) (hK : d∣m^(K+2))
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m)) (t : ℕ) :
    Near (K+1) d (EvenAry.PolyPrefix B (m^((K+1)*E)*t)) := by
  rw [iter_prefix hm hstep]
  let p := d.gcd h
  have hp : p∣h := Nat.gcd_dvd_right d h
  have hpd : d∣p^E := gcd_pow_dvd h d E (by omega) (by omega) hE hpow
  apply iter_reset (p:=(p:ℤ))
  · exact EvenAry.digitD_coeff_zero m
  · exact_mod_cast hK
  · exact_mod_cast hp.trans hhm
  · rw [EvenAry.digitA_coeff_zero]; exact_mod_cast hp.trans hht
  · exact_mod_cast hpd

theorem half_dvd_tri {m : ℕ} (hm : 2∣m) : m/2∣EvenAry.tri m := by
  obtain ⟨h,rfl⟩ := hm
  have he := Mary.two_tri (2*h)
  have he' : EvenAry.tri (2*h)=h*(2*h+1) := by
    have hh : 2*EvenAry.tri (2*h)=2*(h*(2*h+1)) := by rw [he]; ring
    omega
  rw [show 2*h/2=h by omega,he']
  exact dvd_mul_right _ _

/-- Every prime divisor of m divides m/2 when m is a multiple of four. -/
theorem support_half {m p : ℕ} (hm : 4∣m) (hp : p.Prime) (hpm : p∣m) : p∣m/2 := by
  obtain ⟨a,rfl⟩ := hm
  have hh : 4*a/2=2*a := by omega
  rw [hh]
  have hprod : p∣2*(2*a) := by
    rwa [show 2*(2*a)=4*a by ring]
  rcases hp.dvd_mul.mp hprod with hp2|hp2
  · exact dvd_mul_of_dvd_left hp2 _
  · exact hp2

theorem half_pow_supported {m d : ℕ} (hm : 4≤m) (h4 : 4∣m) (hd : 0<d)
    (hs : ∀ p : ℕ, p.Prime → p∣d → p∣m) :
    d∣(m/2)^d := by
  apply (Nat.dvd_pow_self_iff (by omega) (by omega)).2
  intro p h
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp h
  exact Nat.mem_primeFactors.mpr ⟨hp,support_half h4 hp (hs p hp hpd),by omega⟩

theorem state_reset_even {m D E d : ℕ} (hm : 4≤m) (h4 : 4∣m) (hDpos : 0<D)
    (hD : D∣(m/2)^E) (hE : 1≤E) (hdD : d∣D) (t : ℕ) :
    Near (E+1) d (EvenAry.PolyPrefix (Mary.block m (by omega)) (m^resetLength E*t)) := by
  have h2 : 2∣m := dvd_trans (by decide : 2∣4) h4
  have hh : m/2∣m := by
    obtain ⟨a,ha⟩ := h2
    rw [ha,show 2*a/2=a by omega]
    exact dvd_mul_left _ _
  have hpow : D∣m^E := hD.trans (pow_dvd_pow_of_dvd hh _)
  have hdpos : 0<d := by
    by_contra hn
    have hz : d=0 := by omega
    rw [hz] at hdD
    have := Nat.zero_dvd.mp hdD
    omega
  exact prefix_reset_general (by omega) hdpos (by omega : 0<m/2) hE hh
    (half_dvd_tri h2) (hdD.trans hD) (divisor_power hpow hdD)
    (Mary.block_succ m (by omega)) t

end
end MaryReset
