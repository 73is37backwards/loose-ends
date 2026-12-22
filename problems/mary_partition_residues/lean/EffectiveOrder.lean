module

public import problems.mary_partition_residues.lean.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace SmoothOdd

/-- The arithmetic conditions on an effective digit multiplier -1 modulo m, and
-1+2m modulo mp at each prime of d, guarantee the full lift cycle. -/
theorem effective_powers_cover {m d F : ℕ} (hm : 3≤m) (hd : Odd d) (H : Supported m d)
    (hF : F ≡ m-1 [MOD m])
    (hprime : ∀ p : ℕ, p.Prime → p∣d → F ≡ 2*m-1 [MOD m*p])
    (q : ℕ) : ∃ k>0, (F^2)^k ≡ 1+m*q [MOD m*d] := by
  have hFmod : F%m=m-1 := by
    change F%m=(m-1)%m at hF
    simpa [Nat.mod_eq_of_lt (by omega : m-1<m)] using hF
  have hFge : m-1≤F := hFmod ▸ Nat.mod_le F m
  have hFs : 1≤F^2 := by
    have hFpos : 0<F := by omega
    have hh : 0<F^2 := Nat.pow_pos hFpos
    omega
  have hsq : (m-1)^2=1+m*(m-2) := by
    have h1 : m=(m-2)+2 := by omega
    have h2 : m-1=(m-2)+1 := by omega
    rw [h2]
    calc
      ((m-2)+1)^2=1+((m-2)+2)*(m-2) := by ring
      _ = _ := by rw [← h1]
  have hF2 : F^2 ≡ 1 [MOD m] := by
    have h := hF.pow 2
    rw [hsq] at h
    exact h.trans (by simp [Nat.ModEq,Nat.add_mod])
  have hdiv : m∣F^2-1 := (Nat.modEq_iff_dvd' hFs).mp hF2.symm
  let C := (F^2-1)/m
  have hC : F^2=1+m*C := by
    have hh : m*C=F^2-1 := Nat.mul_div_cancel' hdiv
    omega
  have hCd : Nat.Coprime d C := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpC
    have hpm := H p hp hpd
    have hp2 : ¬p∣2 := by
      intro h
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr hd) hpd h)
    have heq : (2*m-1)^2 = 1+m*(4*(m-1)) := by
      have h1 : m=(m-1)+1 := by omega
      have h2 : 2*m-1=2*(m-1)+1 := by omega
      rw [h2]
      calc
        (2*(m-1)+1)^2=1+((m-1)+1)*(4*(m-1)) := by ring
        _ = _ := by rw [← h1]
    have h := (hprime p hp hpd).pow 2
    rw [hC,heq] at h
    have hc : C ≡ 4*(m-1) [MOD p] := Nat.ModEq.mul_left_cancel' (by omega) (Nat.ModEq.add_left_cancel' 1 h)
    have hp4 : p∣4*(m-1) := Nat.modEq_zero_iff_dvd.mp (hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpC))
    rcases hp.dvd_mul.mp hp4 with h4|hsub
    · have h2 : p∣2*2 := by simpa using h4
      rcases hp.dvd_mul.mp h2 with h|h <;> exact hp2 h
    · have he : m-1+1=m := by omega
      rw [← he] at hpm
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hsub).mpr hpm)
  rw [hC]
  exact powers_cover_positive (by omega) hd H hCd q

end SmoothOdd
