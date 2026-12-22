module

public import problems.mary_partition_residues.lean.Order

@[expose] public section

namespace SmoothOdd

theorem supported_of_dvd_pow {m d K : ℕ} (H : d∣m^K) : Supported m d := by
  intro p hp hpd
  exact hp.dvd_of_dvd_pow (hpd.trans H)

theorem supported_of_dvd {m d e : ℕ} (H : Supported m d) (he : e∣d) : Supported m e :=
  fun p hp hpE => H p hp (hpE.trans he)

theorem dvd_pow_of_supported {m d : ℕ} (hm : 0<m) (hd : 0<d) (H : Supported m d) : d∣m^d := by
  apply (Nat.factorization_le_iff_dvd hd.ne' (pow_ne_zero _ hm.ne')).mp
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,nsmul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpd : p∣d
    · have hp1 := (hp.dvd_iff_one_le_factorization hm.ne').mp (H p hp hpd)
      have hp2 := Nat.mul_factorization_le (n:=d) (p:=p)
      have h1 : d.factorization p ≤ p*d.factorization p := by
        simpa using Nat.mul_le_mul_right (d.factorization p) (by exact hp.one_lt.le : 1≤p)
      have h2 : d≤d*m.factorization p := by
        simpa using Nat.mul_le_mul_left d hp1
      exact h1.trans (hp2.trans h2)
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem supported_iff_pow_dvd {m d : ℕ} (hm : 0<m) (hd : 0<d) :
    Supported m d ↔ ∃ K>0, d∣m^K := by
  exact ⟨fun h=>⟨d,hd,dvd_pow_of_supported hm hd h⟩,fun ⟨_,_,h⟩=>supported_of_dvd_pow h⟩

end SmoothOdd
