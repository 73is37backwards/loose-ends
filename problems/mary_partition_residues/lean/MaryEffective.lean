module

public import problems.mary_partition_residues.lean.MaryPrefixPoly

@[expose] public section

namespace Mary
open EvenAry Finset

/-- Scalar obtained by appending digit j-1 and L zeros to initial index zero. -/
def effective (m : ℕ) (hm : 2 ≤ m) (L j : ℕ) : ℕ :=
  block m hm (m^L*(j-1))

theorem one_digit_block (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : 1≤j ∧ j≤m) :
    block m hm (j-1) = j := by
  have h := block_digit m hm 0 j hj
  simpa [block_zero,Prefix] using h

theorem one_digit_prefix (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : 1≤j ∧ j≤m) :
    Prefix (block m hm) (j-1) = tri (j-1) := by
  have h := EvenAry.prefix_digit hm (block_succ m hm) 0 (j-1) (by omega)
  simpa [block_zero,Prefix] using h

theorem effective_succ (m : ℕ) (hm : 2 ≤ m) (L j : ℕ) :
    effective m hm (L+1) j =
      effective m hm L j + m*Prefix (block m hm) (m^L*(j-1)) := by
  unfold effective
  rw [show m^(L+1)*(j-1)=m*(m^L*(j-1)) by rw [pow_succ]; ring,
      EvenAry.block_base hm (block_succ m hm),add_comm]

theorem effective_mod_base (m : ℕ) (hm : 2 ≤ m) (L j : ℕ) (hj : 1≤j ∧ j≤m) :
    effective m hm L j ≡ j [MOD m] := by
  induction L with
  | zero => simp [effective,one_digit_block m hm j hj,Nat.ModEq]
  | succ L ih =>
    rw [effective_succ]
    have hz : m*Prefix (block m hm) (m^L*(j-1)) ≡ 0 [MOD m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa using ih.add hz

theorem effective_mod_prime (m : ℕ) (hm : 2 ≤ m) (p : ℕ) (hp : Odd p) (hpm : p∣m)
    (L j : ℕ) (hL : 1 ≤ L) (hj : 1≤j ∧ j≤m) :
    effective m hm L j ≡ j+m*tri (j-1) [MOD m*p] := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [effective_succ]
    by_cases h : L=0
    · subst L
      simp [effective,one_digit_block m hm j hj,one_digit_prefix m hm j hj,Nat.ModEq]
    · have hL' : 1≤L := by omega
      have hindex : m^L*(j-1)=m*(m^(L-1)*(j-1)) := by
        conv_lhs => rw [show L=L-1+1 by omega,pow_succ]
        ring
      have hz := prefix_odd_block m hm p hp hpm (m^(L-1)*(j-1))
      have hz' : m*Prefix (block m hm) (m^L*(j-1)) ≡ 0 [MOD m*p] := by
        rw [hindex]
        simpa using hz.mul_left' m
      simpa using (ih hL').add hz'

theorem effective_prime_eq (m : ℕ) (hm : 2 ≤ m) (p : ℕ) (hp : Odd p)
    (hpm : p∣m) (L : ℕ) (hL : 1≤L) :
    effective m hm L p ≡ p [MOD m*p] := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  have hpm' : p≤m := Nat.le_of_dvd (by omega) hpm
  have ht : p ∣ tri (p-1) := by
    have hc : p.Coprime 2 := Nat.coprime_two_right.mpr hp
    apply hc.dvd_of_dvd_mul_left
    rw [two_tri,show p-1+1=p by omega]
    exact dvd_mul_left _ _
  have hz : m*tri (p-1) ≡ 0 [MOD m*p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact Nat.mul_dvd_mul_left _ ht
  exact (effective_mod_prime m hm p hp hpm L p hL ⟨hp0,hpm'⟩).trans
    (by simpa using (Nat.ModEq.refl p).add hz)

theorem effective_prime_dvd (m : ℕ) (hm : 2≤m) (p : ℕ) (hp : Odd p)
    (hpm : p∣m) (L : ℕ) (hL : 1≤L) : p∣ effective m hm L p := by
  have h := (effective_prime_eq m hm p hp hpm L hL).of_dvd (dvd_mul_left p m)
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))

theorem effective_prime_quotient (m : ℕ) (hm : 2≤m) (p : ℕ) (hp : Odd p)
    (hpm : p∣m) (L : ℕ) (hL : 1≤L) :
    effective m hm L p / p ≡ 1 [MOD m] := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  have hdiv := effective_prime_dvd m hm p hp hpm L hL
  have h : p*(effective m hm L p / p) ≡ p*1 [MOD m*p] := by
    rw [Nat.mul_div_cancel' hdiv,mul_one]
    exact effective_prime_eq m hm p hp hpm L hL
  have hc := h.cancel_left_div_gcd (Nat.mul_pos (by omega) hp0)
  rw [Nat.gcd_eq_right (dvd_mul_left p m),Nat.mul_div_cancel _ hp0] at hc
  exact hc

end Mary
