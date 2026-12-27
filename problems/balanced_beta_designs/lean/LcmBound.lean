module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic
@[expose] public section

namespace Odd2
open Finset

/-- The extra prime powers between the half ceiling and `n` appear in the central binomial coefficient. -/
theorem lcmUpto_dvd_half_choose (n : ℕ) (hn : 2 ≤ n) :
    Nat.lcmUpto n ∣ Nat.lcmUpto ((n+1)/2) * n.choose (n/2) := by
  let r := n/2
  let m := (n+1)/2
  have hm : 0 < m := by dsimp [m]; omega
  have hrm : r+m=n := by dsimp [r,m]; omega
  have hnr : r ≤ n := by omega
  have hchoose : n.choose r ≠ 0 := (Nat.choose_pos hnr).ne'
  change Nat.lcmUpto n ∣ Nat.lcmUpto m * n.choose r
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (mul_ne_zero (Nat.lcmUpto_ne_zero _) hchoose)]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) hchoose, Finsupp.add_apply,
    Nat.factorization_lcmUpto n hp, Nat.factorization_lcmUpto m hp]
  let L := p.log n
  let J := p.log m
  change L ≤ J + (n.choose r).factorization p
  by_cases hL : L ≤ J
  · omega
  have hJ : L ≤ J+1 := by
    have H : n < p^(J+2) := calc
      n ≤ 2*m := by omega
      _ ≤ p*m := Nat.mul_le_mul_right m hp.two_le
      _ < p * p^(J+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self hp.one_lt _) hp.pos
      _ = p^(J+2) := (pow_succ' p (J+1)).symm
    have := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) H
    omega
  have hLJ : L = J+1 := by omega
  have hq : p^L ≤ n := Nat.pow_log_le_self p (by omega)
  have hmq : m < p^L := by rw [hLJ]; exact Nat.lt_pow_succ_log_self hp.one_lt _
  have hrq : r < p^L := by omega
  have hnmr : n - r = m := by omega
  have hcarry : 0 < (n.choose r).factorization p := by
    rw [Nat.factorization_choose hp hnr (b := L+1) (by change L < L+1; omega)]
    apply Finset.card_pos.mpr
    refine ⟨L, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · omega
    rw [hnmr, Nat.mod_eq_of_lt hrq, Nat.mod_eq_of_lt hmq, hrm]
    exact hq
  omega

/-- The central coefficient on row `n` is at most `2^(2*(n/2))`. -/
theorem central_choose_le (n : ℕ) : n.choose (n/2) ≤ 2^(2*(n/2)) := by
  let r := n/2
  have hr : r ≤ n := by dsimp [r]; omega
  change n.choose r ≤ 2^(2*r)
  by_cases he : n%2=0
  · have hn : n=2*r := by dsimp [r]; omega
    rw [← hn, ← Nat.sum_range_choose]
    apply Finset.single_le_sum (f := fun i ↦ n.choose i) (fun _ _ ↦ Nat.zero_le _)
    exact Finset.mem_range.mpr (by omega)
  · have hn : n=2*r+1 := by dsimp [r]; omega
    have hsym : n.choose (r+1)=n.choose r := by
      rw [← Nat.choose_symm (by omega : r ≤ n)]
      congr 1; omega
    have hsum : n.choose r + n.choose (r+1) ≤ 2^n := by
      rw [← Nat.sum_range_choose]
      have : ({r,r+1} : Finset ℕ) ⊆ Finset.range (n+1) := by
        intro i hi; simp at hi ⊢; omega
      have H := Finset.sum_le_sum_of_subset_of_nonneg this
        (f := fun i : ℕ => n.choose i) (fun _ _ _ ↦ Nat.zero_le _)
      simpa [show r ≠ r+1 by omega] using H
    rw [hsym] at hsum
    have hpw : 2^n = 2^(2*r)*2 := by rw [hn,pow_succ]
    rw [hpw] at hsum
    omega

/-- Elementary upper bound on the least common multiple of the first `n` positive integers. -/
theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> decide
    let m := (n+1)/2
    let r := n/2
    have hrm : r+m=n := by dsimp [m,r]; omega
    have hmn : m<n := by dsimp [m]; omega
    calc
      Nat.lcmUpto n ≤ Nat.lcmUpto m * n.choose r :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (lcmUpto_dvd_half_choose n (by omega))
      _ ≤ 4^m * 2^(2*r) := Nat.mul_le_mul (ih m hmn) (central_choose_le n)
      _ = 4^n := by rw [pow_mul]; norm_num; rw [← pow_add]; congr 1; omega

/-- Pairwise relatively prime exponents of size at most `n` have product at most `4^n`. -/
theorem product_coprime_le_four_pow {ι : Type*} (P : Finset ι) (s : ι → ℕ) (n : ℕ)
    (hpos : ∀ i ∈ P, 0 < s i) (hle : ∀ i ∈ P, s i ≤ n)
    (hcop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (s i) (s j)) :
    (∏ i ∈ P, s i) ≤ 4^n := by
  have H : (∏ i ∈ P, s i) ∣ Nat.lcmUpto n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp (hcop i hi j hj hij)
    · intro i hi
      rw [Nat.lcmUpto]
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos i hi, hle i hi⟩)
  exact (Nat.le_of_dvd (Nat.lcmUpto_pos _) H).trans (lcmUpto_le_four_pow _)

#print axioms lcmUpto_le_four_pow
#print axioms product_coprime_le_four_pow

end Odd2
