/-
Upstream: Rotem Ashkenazi, lean-classics, commit
7f3ccc270d7261c7d9a0f7c9f411d5d36f83a1e7 (Apache-2.0; see LICENSE).
Modified for this repository: added the Lean module/public-section wrapper.
No theorem statements were changed.
-/

module

public import Mathlib

@[expose] public section

/-!
# Harmonic means of Fibonacci numbers: Conjecture 1.19 of Mandal–Mohan

Mandal and Mohan, *Integral Means of Fibonacci Numbers* (arXiv:2611.32519), Conjecture 1.19:
for `k ≥ 3`, the number `n^k / (1/F_1^k + ⋯ + 1/F_n^k)` is an integer only for `n = 1, 2`.

Proof outline. Write `S = ∑_{i ≤ n} 1/F_i^k = U/V` in lowest terms. If `n^k / S ∈ ℕ`, then
`U ∣ n^k`, so `V ≤ U ≤ n^k`; the inequality `V ≤ U` holds because `S ≥ 1`.

Call an index `m ≤ n` *isolated* if `F_m` is coprime to every other `F_i` with `i ≤ n`. For an
isolated `m`, the term `1/F_m^k` cannot cancel against the others, so `F_m^k ∣ V`.

* For `n ≥ 15`, Bertrand's postulate gives a prime `p ∈ (n/2, n]`. It is isolated, because
  `gcd(F_i, F_p) = F_{gcd(i,p)} = F_1 = 1`, and `F_p ≥ 2p > n`. Hence `V ≥ F_p^k > n^k`.
* For `4 ≤ n ≤ 14`, one or two explicit isolated indices give the same contradiction.
* For `n = 3`, the numerator is `2^{k+1} + 1`, which is not a power of `3` when `k ≥ 3`.
-/

namespace FibHarmonic

open Nat Finset

/-- `S(n, k) = ∑_{i=1}^n 1 / F_i^k`. -/
def hsum (n k : ℕ) : ℚ := ∑ i ∈ Icc 1 n, 1 / (fib i : ℚ) ^ k

/-- Clearing denominators: `(∑ 1/g i) · ∏ g i` is a natural number. -/
theorem sum_inv_mul_prod (s : Finset ℕ) (g : ℕ → ℕ) (hg : ∀ i ∈ s, g i ≠ 0) :
    ∃ a : ℕ, (∑ i ∈ s, 1 / (g i : ℚ)) * ∏ i ∈ s, (g i : ℚ) = a := by
  refine ⟨∑ i ∈ s, ∏ j ∈ s.erase i, g j, ?_⟩
  rw [Finset.sum_mul]; push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase s (fun j => (g j : ℚ)) hi]
  have : (g i : ℚ) ≠ 0 := by exact_mod_cast hg i hi
  field_simp

/-- Let `q, D` be coprime and `x · D ∈ ℕ`. Then `q` divides the reduced denominator of `1/q + x`. -/
theorem dvd_den {q D a : ℕ} (hq : q ≠ 0) (hD : D ≠ 0) (hcop : Nat.Coprime q D) {x : ℚ}
    (hx : x * D = a) : q ∣ (1 / (q : ℚ) + x).den := by
  set S : ℚ := 1 / (q : ℚ) + x with hS
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have key : S * ((q : ℚ) * D) = ((D + q * a : ℕ) : ℚ) := by
    rw [hS]; push_cast; rw [← hx]; field_simp
  have hden : (S.den : ℚ) ≠ 0 := by exact_mod_cast S.den_nz
  have h2 : (S.num : ℚ) * ((q : ℚ) * D) = ((D + q * a : ℕ) : ℚ) * S.den := by
    rw [← Rat.mul_den_eq_num, ← key]; ring
  have h3 : (S.num : ℤ) * ((q : ℤ) * D) = ((D + q * a : ℕ) : ℤ) * S.den := by exact_mod_cast h2
  have hdvd : (q : ℤ) ∣ ((D + q * a : ℕ) : ℤ) * S.den := ⟨S.num * D, by rw [← h3]; ring⟩
  have hcop' : Nat.Coprime q (D + q * a) := by
    rw [show D + q * a = D + a * q by ring, Nat.coprime_add_mul_right_right]; exact hcop
  have hcopZ : IsCoprime (q : ℤ) ((D + q * a : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop'
  exact Int.natCast_dvd_natCast.1 (hcopZ.dvd_of_dvd_mul_left hdvd)

/-- An index `m ∈ [1, n]` whose Fibonacci number is coprime to all other `F_i` with `i ≤ n` has
`F_m^k` dividing the reduced denominator of `S(n, k)`. -/
theorem isolated_dvd {n k m : ℕ} (hm : m ∈ Icc 1 n)
    (hiso : ∀ i ∈ Icc 1 n, i ≠ m → Nat.Coprime (fib i) (fib m)) :
    fib m ^ k ∣ (hsum n k).den := by
  have hpos : ∀ i ∈ Icc 1 n, 0 < fib i := fun i hi => fib_pos.2 (by simp at hi; omega)
  have hsplit : hsum n k = 1 / ((fib m ^ k : ℕ) : ℚ) + ∑ i ∈ (Icc 1 n).erase m, 1 / ((fib i ^ k : ℕ) : ℚ) := by
    rw [hsum, ← Finset.add_sum_erase _ _ hm]; push_cast; rfl
  obtain ⟨a, ha⟩ := sum_inv_mul_prod ((Icc 1 n).erase m) (fun i => fib i ^ k)
    (fun i hi => pow_ne_zero _ (hpos i (Finset.mem_of_mem_erase hi)).ne')
  rw [hsplit]
  refine dvd_den (D := ∏ i ∈ (Icc 1 n).erase m, fib i ^ k) (a := a)
    (pow_ne_zero _ (hpos m hm).ne') ?_ ?_ (by push_cast at ha ⊢; exact ha)
  · exact Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hpos i (Finset.mem_of_mem_erase hi)).ne'
  · refine Nat.Coprime.prod_right fun i hi => ?_
    exact (hiso i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)).symm.pow k k

theorem one_le_hsum {n k : ℕ} (hn : 1 ≤ n) : 1 ≤ hsum n k := by
  have h1 : (1 : ℕ) ∈ Icc 1 n := by simp; omega
  calc (1 : ℚ) = 1 / (fib 1 : ℚ) ^ k := by simp
    _ ≤ hsum n k := Finset.single_le_sum (f := fun i => 1 / (fib i : ℚ) ^ k)
        (fun i _ => by positivity) h1

/-- If `n^k / S(n,k)` is a natural number, then the reduced denominator of `S(n,k)` is at most
`n^k`. -/
theorem den_le {n k c : ℕ} (hn : 1 ≤ n) (hc : (n : ℚ) ^ k / hsum n k = c) :
    (hsum n k).den ≤ n ^ k := by
  set S := hsum n k
  have hS1 : 1 ≤ S := one_le_hsum hn
  have hS0 : (0 : ℚ) < S := by linarith
  have hnum : 0 < S.num := Rat.num_pos.2 hS0
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hnumQ : (S.num : ℚ) = (N : ℚ) := by rw [hN]; rfl
  have hSN : S * S.den = N := by rw [Rat.mul_den_eq_num, hnumQ]
  have e1 : ((n ^ k * S.den : ℕ) : ℚ) = ((c * N : ℕ) : ℚ) := by
    have : (n : ℚ) ^ k = c * S := by rw [← hc]; field_simp
    push_cast; rw [this, mul_assoc, hSN]
  have e3 : n ^ k * S.den = c * N := by exact_mod_cast e1
  have hred : Nat.Coprime N S.den := by
    have := S.reduced; rw [hN] at this; simpa using this
  have hN0 : 0 < N := by omega
  have hdiv : N ∣ n ^ k := by
    have : N ∣ n ^ k * S.den := ⟨c, by rw [e3]; ring⟩
    exact hred.dvd_of_dvd_mul_right this
  have hle1 : N ≤ n ^ k := Nat.le_of_dvd (by positivity) hdiv
  have hle2 : S.den ≤ N := by
    have h : (S.den : ℚ) ≤ N := by
      rw [← hSN]; nlinarith [show (0 : ℚ) ≤ S.den by positivity]
    exact_mod_cast h
  omega

theorem two_mul_le_fib (j : ℕ) : 2 * (j + 8) ≤ fib (j + 8) ∧ 2 * (j + 9) ≤ fib (j + 9) := by
  induction j with
  | zero => decide
  | succ j ih =>
    refine ⟨by simpa [show j + 1 + 8 = j + 9 by ring] using ih.2, ?_⟩
    have : fib (j + 1 + 9) = fib (j + 8) + fib (j + 9) := by
      rw [show j + 1 + 9 = (j + 8) + 2 by ring, fib_add_two]
    omega

/-- Coprimality from the gcd identity: `gcd(F_i, F_m) = F_{gcd(i,m)} = 1` when `gcd(i, m) = 1`. -/
theorem coprime_fib_of_coprime {i m : ℕ} (h : Nat.Coprime i m) : Nat.Coprime (fib i) (fib m) := by
  unfold Nat.Coprime; rw [← fib_gcd, h, fib_one]

/-- The main contradiction. Let `M` be a set of isolated indices, of size one or two, with
`∏_{m ∈ M} F_m > n`. Then `n^k / S(n,k)` is not a natural number. -/
theorem not_int_of_isolated {n k : ℕ} (hn : 1 ≤ n) (hk : k ≠ 0) {m₁ m₂ : ℕ}
    (h₁ : m₁ ∈ Icc 1 n) (h₂ : m₂ ∈ Icc 1 n)
    (hiso₁ : ∀ i ∈ Icc 1 n, i ≠ m₁ → Nat.Coprime (fib i) (fib m₁))
    (hiso₂ : ∀ i ∈ Icc 1 n, i ≠ m₂ → Nat.Coprime (fib i) (fib m₂))
    (hbig : n < (if m₁ = m₂ then fib m₁ else fib m₁ * fib m₂)) :
    ¬ ∃ c : ℕ, (n : ℚ) ^ k / hsum n k = c := by
  rintro ⟨c, hc⟩
  have hle := den_le hn hc
  have hd₁ := isolated_dvd (k := k) h₁ hiso₁
  have hden0 : 0 < (hsum n k).den := (hsum n k).den_pos
  split_ifs at hbig with heq
  · have := Nat.le_of_dvd hden0 hd₁
    have : fib m₁ ^ k ≤ n ^ k := le_trans this hle
    have := (Nat.pow_le_pow_iff_left hk).1 this
    omega
  · have hd₂ := isolated_dvd (k := k) h₂ hiso₂
    have hcop : Nat.Coprime (fib m₁ ^ k) (fib m₂ ^ k) := (hiso₂ m₁ h₁ heq).pow k k
    have hprod : (fib m₁ * fib m₂) ^ k ∣ (hsum n k).den := by
      rw [mul_pow]; exact hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    have := le_trans (Nat.le_of_dvd hden0 hprod) hle
    have := (Nat.pow_le_pow_iff_left hk).1 this
    omega

/-- The case `n = 3`: `3^k / S(3,k)` is not an integer for `k ≥ 3`. -/
theorem not_int_three {k : ℕ} (hk : 3 ≤ k) : ¬ ∃ c : ℕ, (3 : ℚ) ^ k / hsum 3 k = c := by
  rintro ⟨c, hc⟩
  have hS : hsum 3 k = ((2 : ℚ) ^ (k + 1) + 1) / 2 ^ k := by
    simp [hsum, Finset.sum_Icc_succ_top, fib_add_two]
    field_simp; ring
  rw [hS] at hc
  have hpos : ((2 : ℚ) ^ (k + 1) + 1) ≠ 0 := by positivity
  have e : (6 : ℚ) ^ k = c * ((2 : ℚ) ^ (k + 1) + 1) := by
    rw [← hc, show (6 : ℚ) = 3 * 2 by norm_num, mul_pow]; field_simp
  have e' : 6 ^ k = c * (2 ^ (k + 1) + 1) := by exact_mod_cast e
  have hdvd : 2 ^ (k + 1) + 1 ∣ 3 ^ k * 2 ^ k :=
    ⟨c, by rw [← mul_pow, show (3 : ℕ) * 2 = 6 from rfl, e']; ring⟩
  have hcop : Nat.Coprime (2 ^ (k + 1) + 1) (2 ^ k) := by
    apply Nat.Coprime.pow_right
    have hodd : Odd (2 ^ (k + 1) + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
    exact Nat.coprime_two_right.2 hodd
  have h3 : 2 ^ (k + 1) + 1 ∣ 3 ^ k := hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h3
  -- `16 ∣ 2^(k+1)`, so `3^j ≡ 1 (mod 16)`, forcing `4 ∣ j`, hence `3^j ≡ 1 (mod 5)`.
  have h16 : 2 ^ (k + 1) % 16 = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
    rw [show t + 3 + 1 = t + 4 by ring, pow_add]; simp [Nat.mul_mod_left]
  have h81_16 : ∀ q, 81 ^ q % 16 = 1 := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ, Nat.mul_mod, ih]
  have h81_5 : ∀ q, 81 ^ q % 5 = 1 := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ, Nat.mul_mod, ih]
  have hj16 : 3 ^ j % 16 = 1 := by omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ j = 4 * q + r := ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hsplit : 3 ^ (4 * q + r) = 81 ^ q * 3 ^ r := by rw [pow_add, pow_mul]; norm_num
  rw [hsplit, Nat.mul_mod, h81_16] at hj16
  have hr0 : r = 0 := by interval_cases r <;> simp_all
  subst hr0
  have h5 : (2 ^ (k + 1) + 1) % 5 = 1 := by rw [hj, hsplit, pow_zero, mul_one, h81_5]
  have : 5 ∣ 2 ^ (k + 1) := by omega
  have := (Nat.prime_five.dvd_of_dvd_pow this)
  omega

/-- **Conjecture 1.19 (Mandal–Mohan).** For `k ≥ 3` and `n ≥ 1`, the number
`n^k / ∑_{i=1}^n F_i^{-k}` is a natural number if and only if `n = 1` or `n = 2`. -/
theorem conjecture_1_19 {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (∃ c : ℕ, (n : ℚ) ^ k / hsum n k = c) ↔ n = 1 ∨ n = 2 := by
  have hk0 : k ≠ 0 := by omega
  constructor
  · intro h
    by_contra hne
    have hn3 : 3 ≤ n := by omega
    rcases Nat.lt_or_ge n 15 with hsmall | hlarge
    · interval_cases n
      · exact not_int_three hk h
      · exact not_int_of_isolated (m₁ := 3) (m₂ := 4) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 4) (m₂ := 5) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 4) (m₂ := 5) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 4) (m₂ := 5) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 5) (m₂ := 7) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 5) (m₂ := 7) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 7) (m₂ := 7) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 7) (m₂ := 7) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 7) (m₂ := 7) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 11) (m₂ := 11) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
      · exact not_int_of_isolated (m₁ := 11) (m₂ := 11) (by norm_num) hk0 (by decide) (by decide)
          (by decide) (by decide) (by decide) h
    · -- Bertrand: a prime `p` with `n/2 < p ≤ n`.
      obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hpn : p ≤ n := by omega
      have hp8 : 8 ≤ p := by omega
      have hpmem : p ∈ Icc 1 n := by simp; omega
      have hiso : ∀ i ∈ Icc 1 n, i ≠ p → Nat.Coprime (fib i) (fib p) := by
        intro i hi hip
        simp at hi
        apply coprime_fib_of_coprime
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        have h2p : n < 2 * p := by omega
        rintro ⟨t, rfl⟩
        rcases t with _ | _ | t
        · omega
        · simp at hip
        · nlinarith
      have hfib : n < fib p := by
        obtain ⟨j, rfl⟩ : ∃ j, p = j + 8 := ⟨p - 8, by omega⟩
        have := (two_mul_le_fib j).1
        omega
      exact not_int_of_isolated (m₁ := p) (m₂ := p) hn hk0 hpmem hpmem hiso hiso
        (by simpa using hfib) h
  · rintro (rfl | rfl)
    · exact ⟨1, by simp [hsum]⟩
    · refine ⟨2 ^ (k - 1), ?_⟩
      have hS : hsum 2 k = 2 := by simp [hsum, Finset.sum_Icc_succ_top]; norm_num
      rw [hS]; push_cast
      have h2k : (2 : ℚ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [h2k]; field_simp

end FibHarmonic
