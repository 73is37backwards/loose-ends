module


public import problems.mary_partition_residues.lean.MaryResetAllState
public import problems.mary_partition_residues.lean.MaryEvenEffective
public import problems.mary_partition_residues.lean.Support

@[expose] public section

namespace MaryReset

theorem resetLength_ge_two {E : ℕ} (hE : 1≤E) : 2≤resetLength E := by
  unfold resetLength
  have h := Nat.mul_le_mul_right E (show 2≤E+1 by omega)
  omega

theorem macro_eq_double (m : ℕ) (hm : 3≤m) (E : ℕ) :
    macroScalar m (by omega) E = Mary.doubleEffective m (by omega) (resetLength E) := by
  simp [macroScalar,macroIndex,pairIndex,Mary.doubleEffective,show m-1-1=m-2 by omega]

theorem macro_four {m E : ℕ} (hm : 4≤m) (h4 : 4∣m) (hE : 1≤E) :
    macroScalar m (by omega) E ≡ 1+2*m [MOD 4*m] := by
  rw [macro_eq_double m (by omega)]
  exact Mary.double_effective_four m (by omega) h4 (resetLength E) (resetLength_ge_two hE)

theorem macro_odd {m E p : ℕ} (hm : 4≤m) (hp : p.Prime) (hp2 : p≠2) (hpm : p∣m)
    (hE : 1≤E) : macroScalar m (by omega) E ≡ 1+m*(p-2) [MOD m*p] := by
  rw [macro_eq_double m (by omega)]
  have he := Mary.double_effective_odd m (by omega) p (hp.odd_of_ne_two hp2) hpm
    (resetLength E) (resetLength_ge_two hE)
  have hpgt : 2≤p := hp.two_le
  have hh : 1+m*(p-2)+2*m ≡ 1 [MOD m*p] := by
    have h : m*(p-2)+2*m=m*p := by
      have hh : p-2+2=p := by omega
      nlinarith
    rw [add_assoc,h]
    simp [Nat.ModEq]
  exact Nat.ModEq.add_right_cancel' (2*m) (he.trans hh.symm)

theorem pair_mod_two {m j : ℕ} (hm : 4≤m) (h4 : 4∣m) (hj : 1≤j ∧ j<m)
    (hodd : Odd j) : pairScalar m (by omega) j ≡ j+m [MOD 2*m] := by
  simp only [pairScalar,pairIndex,mul_zero,zero_add,show m-1-1=m-2 by omega]
  exact Mary.final_two_digit m (by omega) h4 j hj hodd


theorem coprime_lift_supported {m D a b : ℕ} (H : SmoothOdd.Supported m D)
    (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime (m*D) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have hpm : p∣m := by
    rcases hp.dvd_mul.mp hpd with hpM|hpD
    · exact hpM
    · exact H p hp hpD
  have h0 := Nat.modEq_zero_iff_dvd.mpr hpa
  have hbp : p∣b := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd hpm).symm.trans h0)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hb hbp hpm)

theorem effective_factor {m D E p : ℕ} (hm : 4≤m) (h4 : 4∣m) (hE : 1≤E)
    (H : SmoothOdd.Supported m D) (hp : p.Prime) (hpd : p∣D) :
    ∃ a : ℕ, Mary.effective m (by omega) (resetLength E) p = p*a ∧ a.Coprime (m*D) := by
  have hL : 1≤resetLength E := by have := resetLength_ge_two hE; omega
  by_cases hp2 : p=2
  · subst p
    have hdiv := Mary.effective_two_dvd m (by omega) h4 (resetLength E) hL
    refine ⟨_,(Nat.mul_div_cancel' hdiv).symm,?_⟩
    exact coprime_lift_supported H
      (Mary.effective_two_quotient m (by omega) h4 (resetLength E) hL)
      (Mary.half_plus_one_coprime m h4)
  · have hpm := H p hp hpd
    have hodd := hp.odd_of_ne_two hp2
    have hdiv := Mary.effective_prime_dvd m (by omega) p hodd hpm (resetLength E) hL
    refine ⟨_,(Nat.mul_div_cancel' hdiv).symm,?_⟩
    exact coprime_lift_supported H
      (Mary.effective_prime_quotient m (by omega) p hodd hpm (resetLength E) hL)
      (Nat.coprime_one_left m)

end MaryReset
