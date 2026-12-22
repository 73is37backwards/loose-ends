module

public import problems.hosoya_star_gcd.lean.GCDCore
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace Hosoya

/-- Squaring a positive modulus leaves its GCD with d unchanged precisely
when no prime dividing that modulus occurs excessively in d. Includes d=0. -/
theorem gcd_square_eq_iff (d L : ℕ) (hL : L ≠ 0) :
    Nat.gcd d (L^2) = Nat.gcd d L ↔
      ∀ p : ℕ, p.Prime → p ∣ L → ¬ p^(L.factorization p+1) ∣ d := by
  constructor
  · intro he p hp hpL hd
    have he1 : 1 ≤ L.factorization p := (hp.dvd_iff_one_le_factorization hL).mp hpL
    have hpow : p^(L.factorization p+1) ∣ L^2 := by
      apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hL)).mpr
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
    have hg := Nat.dvd_gcd hd hpow
    rw [he] at hg
    have hbad := (hp.pow_dvd_iff_le_factorization hL).mp (dvd_trans hg (Nat.gcd_dvd_right _ _))
    omega
  · intro h
    apply Nat.dvd_antisymm
    · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro p k hp hpk
      have hd := dvd_trans hpk (Nat.gcd_dvd_left _ _)
      have hL2 := dvd_trans hpk (Nat.gcd_dvd_right _ _)
      apply Nat.dvd_gcd hd
      apply (hp.pow_dvd_iff_le_factorization hL).mpr
      by_contra hn
      have hlt : L.factorization p < k := by omega
      have hle := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hL)).mp hL2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      have hpL : p ∣ L := (hp.dvd_iff_one_le_factorization hL).mpr (by omega)
      exact h p hp hpL (dvd_trans (pow_dvd_pow p (by omega)) hd)
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      exact dvd_trans (Nat.gcd_dvd_right _ _) (by simp [pow_two, dvd_mul_right])

/-- The arithmetic criterion for a pair of integer endpoints after
normalisation by their local stride GCD. -/
theorem gcd3_square_eq_iff (a b L : ℤ) (hL : L ≠ 0) :
    gcd3 a b (L^2) = gcd3 a b L ↔
      ∀ p : ℕ, p.Prime → p ∣ L.natAbs →
        ¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ a ∨
        ¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ b := by
  have ha : L.natAbs ≠ 0 := by simpa using hL
  have hx : gcd3 a b (L^2) = Nat.gcd (Int.gcd a b) (L.natAbs^2) := by
    simp [gcd3, Int.gcd, Int.natAbs_pow]
  have hy : gcd3 a b L = Nat.gcd (Int.gcd a b) L.natAbs := by
    simp [gcd3, Int.gcd]
  rw [hx, hy, gcd_square_eq_iff _ _ ha]
  simp only [Int.dvd_gcd_iff, not_and_or]

/-- Equality of the two normalised triangle GCDs is equivalent to the
separate prime-power exclusion at both endpoint pairs. -/
theorem normalized_prime_criterion (a c u w L : ℤ) (hL : L ≠ 0)
    (hcommon : Nat.gcd (gcd3 c w (L^2)) (gcd3 a u (L^2)) = gcd3 a u L)
    (hcommon' : gcd3 a u L = gcd3 c w L) :
    gcd3 c w (L^2) = gcd3 a u (L^2) ↔
      ∀ p : ℕ, p.Prime → p ∣ L.natAbs →
        ((¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ a ∨
          ¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ u) ∧
         (¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ c ∨
          ¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ w)) := by
  have he : gcd3 c w (L^2) = gcd3 a u (L^2) ↔
      gcd3 a u (L^2) = gcd3 a u L ∧ gcd3 c w (L^2) = gcd3 c w L := by
    constructor
    · intro h
      rw [h, Nat.gcd_self] at hcommon
      constructor
      · exact hcommon
      · rw [h, hcommon, hcommon']
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂,hcommon']
  rw [he, gcd3_square_eq_iff _ _ _ hL, gcd3_square_eq_iff _ _ _ hL]
  constructor
  · rintro ⟨h₁,h₂⟩ p hp hd
    exact ⟨h₁ p hp hd, h₂ p hp hd⟩
  · intro h
    exact ⟨fun p hp hd => (h p hp hd).1, fun p hp hd => (h p hp hd).2⟩

#print axioms Hosoya.gcd_square_eq_iff
#print axioms Hosoya.normalized_prime_criterion

end Hosoya
