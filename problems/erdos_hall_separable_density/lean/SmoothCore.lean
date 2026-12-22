module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Finset
namespace ErdosHall
noncomputable section

/-- Full small-prime factor of m, with every prime-power multiplicity retained. -/
def smoothFac (m y : ℕ) : ℕ →₀ ℕ := m.factorization.filter (· ≤ y)

def smoothPart (m y : ℕ) : ℕ := (smoothFac m y).prod (· ^ ·)

theorem smoothFac_le (m y : ℕ) : smoothFac m y ≤ m.factorization := by
  intro p
  simp [smoothFac, Finsupp.filter_apply]
  split <;> omega

theorem smoothPart_factorization (m y : ℕ) :
    (smoothPart m y).factorization = smoothFac m y :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (smoothFac_le m y)

theorem smoothPart_dvd (m y : ℕ) : smoothPart m y ∣ m :=
  Nat.prod_pow_dvd_of_le_factorization (smoothFac_le m y)

theorem smoothPart_pos {m : ℕ} (hm : 0 < m) (y : ℕ) : 0 < smoothPart m y := by
  exact Nat.pos_of_dvd_of_pos (smoothPart_dvd m y) hm

theorem smoothPart_primeFactors (m y : ℕ) :
    (smoothPart m y).primeFactors = m.primeFactors.filter (· ≤ y) := by
  rw [← Nat.support_factorization, smoothPart_factorization, smoothFac, Finsupp.support_filter,
    Nat.support_factorization]

theorem smoothPart_smooth {m : ℕ} (hm : 0 < m) (y : ℕ) :
    ∀ q : ℕ, q.Prime → q ∣ smoothPart m y → q ≤ y := by
  intro q hq hqd
  have H := Nat.mem_primeFactors.mpr ⟨hq,hqd,(smoothPart_pos hm y).ne'⟩
  rw [smoothPart_primeFactors] at H
  exact (Finset.mem_filter.mp H).2

theorem dvd_smoothPart_of_le {m d y : ℕ} (hm : 0 < m) (hd : d ∣ m) (hdy : d ≤ y) :
    d ∣ smoothPart m y := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  rw [← Nat.factorization_le_iff_dvd hdpos.ne' (smoothPart_pos hm y).ne', smoothPart_factorization]
  have H := (Nat.factorization_le_iff_dvd hdpos.ne' hm.ne').mpr hd
  intro q
  by_cases hq : q ≤ y
  · simpa [smoothFac, Finsupp.filter_apply, hq] using H q
  · have hq' : d < q := by omega
    simp [smoothFac, hq, Nat.factorization_eq_zero_of_lt hq']

theorem smoothPart_divisors_card {m : ℕ} (hm : 0 < m) (y : ℕ) :
    (smoothPart m y).divisors.card = ∏ p ∈ m.primeFactors.filter (·≤y), (m.factorization p+1) := by
  rw [Nat.card_divisors (smoothPart_pos hm y).ne', smoothPart_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [smoothPart_factorization]
  simp [smoothFac, (Finset.mem_filter.mp hp).2]

theorem smoothPart_card_dvd {m : ℕ} (hm : 0 < m) (y : ℕ) :
    (smoothPart m y).divisors.card ∣ m.divisors.card := by
  rw [smoothPart_divisors_card hm, Nat.card_divisors hm.ne']
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem smoothPart_card_nested_dvd {m : ℕ} (hm : 0 < m) {y z : ℕ} (hyz : y ≤ z) :
    (smoothPart m y).divisors.card ∣ (smoothPart m z).divisors.card := by
  rw [smoothPart_divisors_card hm, smoothPart_divisors_card hm]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 hyz⟩

/-- A number with all prime factors at most y, if larger than y, has a divisor
strictly between y and y² inclusive. -/
theorem smooth_crossing {N y : ℕ} (hy : 1 ≤ y) (hN : y < N)
    (hs : ∀ q : ℕ, q.Prime → q∣N → q≤y) :
    ∃ d : ℕ, d∣N ∧ y<d ∧ d≤y^2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨q,hq,hqN⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    obtain ⟨k,hk⟩ := hqN
    have hqy := hs q hq ⟨k,hk⟩
    have hkpos : 0 < k := by
      by_contra h
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      omega
    have hq2 := hq.two_le
    have hklt : k < N := by
      rw [hk]
      calc
        k < 2*k := by omega
        _ ≤ q*k := Nat.mul_le_mul_right k hq2
    by_cases hky : y < k
    · have hsk : ∀ r : ℕ, r.Prime → r∣k → r≤y := by
        intro r hr hrk
        exact hs r hr (dvd_trans hrk (by rw [hk]; exact Nat.dvd_mul_left k q))
      obtain ⟨d,hd,hdy,hd2⟩ := ih k hklt hky hsk
      exact ⟨d,dvd_trans hd (by rw [hk]; exact Nat.dvd_mul_left k q),hdy,hd2⟩
    · refine ⟨N,dvd_refl N,hN,?_⟩
      rw [hk,pow_two]
      exact Nat.mul_le_mul hqy (by omega)

/-- A y-smooth integer at least z>y³ has two different divisors in (y,z). -/
theorem smooth_large_two_divisors {N y z : ℕ} (hy : 1 < y) (hz : y^3 < z)
    (hN : z ≤ N) (hs : ∀ q : ℕ, q.Prime → q∣N → q≤y) :
    ∃ d e : ℕ, d∣N ∧ e∣N ∧ y<d ∧ d<e ∧ e<z := by
  have hy2 : y^2 ≤ y^3 := by
    calc
      y^2 = y^2*1 := by simp
      _ ≤ y^2*y := Nat.mul_le_mul_left _ (by omega)
      _ = y^3 := by ring
  have hy1 : y ≤ y^2 := by
    calc
      y = y*1 := by simp
      _ ≤ y*y := Nat.mul_le_mul_left _ (by omega)
      _ = y^2 := by ring
  obtain ⟨d,hd,hdy,hd2⟩ := smooth_crossing (by omega) (by omega : y<N) hs
  obtain ⟨k,hk⟩ := hd
  have hk1 : k ≠ 1 := by
    intro he
    simp [he] at hk
    omega
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqN : q∣N := dvd_trans hqk (by rw [hk]; exact Nat.dvd_mul_left k d)
  have hqy := hs q hq hqN
  have hde : d<d*q := by
    calc
      d < d*2 := by omega
      _ ≤ d*q := Nat.mul_le_mul_left _ hq.two_le
  have he3 : d*q ≤ y^3 := by
    calc
      _ ≤ y^2*y := Nat.mul_le_mul hd2 hqy
      _ = y^3 := by ring
  obtain ⟨r,hr⟩ := hqk
  refine ⟨d,d*q,⟨k,hk⟩,⟨r,?_⟩,hdy,hde,by omega⟩
  rw [hk,hr]
  ring

end
end ErdosHall
