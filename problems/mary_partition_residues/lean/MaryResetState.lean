module


public import problems.mary_partition_residues.lean.MaryResetTransport
public import problems.mary_partition_residues.lean.MaryEffective

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

/-- A common zero suffix for all divisors of D. -/
def resetLength (E : ℕ) : ℕ := (E+1)*E

theorem divisor_power {m D E d : ℕ} (hD : D∣m^E) (hdD : d∣D) :
    d∣m^(E+2) := by
  apply dvd_trans (dvd_trans hdD hD)
  rw [pow_add]
  exact dvd_mul_right _ _

theorem state_reset {m D E d : ℕ} (hm : 2≤m) (hD : D∣m^E) (hDodd : Odd D)
    (hE : 1≤E) (hdD : d∣D) (t : ℕ) :
    Near (E+1) d (EvenAry.PolyPrefix (Mary.block m hm) (m^resetLength E*t)) := by
  have hd : 0<d := by
    by_contra hn
    have hz : d=0 := by omega
    rw [hz] at hdD
    have hDz := Nat.zero_dvd.mp hdD
    obtain ⟨k,hk⟩ := hDodd
    omega
  exact prefix_reset hm hd (hDodd.of_dvd_nat hdD) hE (dvd_trans hdD hD)
    (divisor_power hD hdD) (Mary.block_succ m hm) t

theorem state_extend {m D E d : ℕ} (hm : 2≤m) (hD : D∣m^E)
    (hdD : d∣D) {t : ℕ} (h : Near (E+1) d (EvenAry.PolyPrefix (Mary.block m hm) t))
    (j : ℕ) (hj : 1≤j ∧ j≤m) :
    Mary.block m hm (m^resetLength E*(m*t+(j-1))) ≡
      Mary.block m hm t*Mary.effective m hm (resetLength E) j [MOD m*d] := by
  exact effective_digit hm (Mary.block_zero m hm) (Mary.block_succ m hm)
    (divisor_power hD hdD) h (j-1) (by omega) (resetLength E)

theorem state_zeros {m D E d : ℕ} (hm : 2≤m) (hD : D∣m^E)
    (hdD : d∣D) {t : ℕ} (h : Near (E+1) d (EvenAry.PolyPrefix (Mary.block m hm) t))
    (L : ℕ) :
    Mary.block m hm (m^L*t) ≡ Mary.block m hm t [MOD m*d] :=
  zeros_preserve hm (Mary.block_zero m hm) (Mary.block_succ m hm)
    (divisor_power hD hdD) h L

theorem state_unboundedness {m D E : ℕ} (hm : 2≤m) (hD : D∣m^E)
    {r t : ℕ} (ht : 0<t)
    (h : Near (E+1) D (EvenAry.PolyPrefix (Mary.block m hm) t))
    (hr : Mary.block m hm t ≡ r [MOD m*D]) (N : ℕ) :
    ∃ n>N, Mary.b m hm n ≡ r [MOD m*D] := by
  have hs := state_zeros hm (d:=D) hD (dvd_refl D) h (N+1)
  have he' : ∀ q : ℕ, q+1≤m^(q+1) := by
    intro q
    induction q with
    | zero => simpa using (show 1≤m by omega)
    | succ q ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul_right m ih
      have hh := Nat.mul_le_mul_left (q+1) hm
      omega
  have he := he' N
  have hh := Nat.mul_le_mul_left (m^(N+1)) (show 1≤t by omega)
  have hh' := Nat.mul_le_mul_right (m^(N+1)*t) (show 1≤m by omega)
  exact ⟨m*(m^(N+1)*t),by omega,hs.trans hr⟩

end
end MaryReset
