module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic

@[expose] public section

namespace ZelinskyTau
open Finset
set_option maxRecDepth 10000
theorem choose_scale (n J : ℕ) (hJ : 2^(4*2^J)≤n) :
    ∃ j≥J, 2^(4*2^j)≤n ∧ n<2^(8*2^j) := by
  have hex : ∃ k : ℕ, n < 2^(4*2^(J+k+1)) := by
    refine ⟨n, ?_⟩
    have h : n < 2^(J+n+1) := by
      exact (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hbig : J+n+1 < 2^(J+n+1) := Nat.lt_two_pow_self
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let k := Nat.find hex
  have hk : n < 2^(4*2^(J+k+1)) := Nat.find_spec hex
  have hlow : 2^(4*2^(J+k))≤n := by
    by_cases hz : k=0
    · simpa [hz] using hJ
    · have hnot := Nat.find_min hex (show k-1 < Nat.find hex by dsimp [k]; omega)
      have he : J+(k-1)+1=J+k := by omega
      exact Nat.le_of_not_gt (by simpa [he] using hnot)
  refine ⟨J+k, by omega, hlow, ?_⟩
  rw [pow_succ] at hk
  convert hk using 2; ring

private theorem double_growth (K j : ℕ) (h0 : 2*(40+K+1)≤2^40) (hj : 40≤j) :
    2*(j+K+1)≤2^j := by
  induction j, hj using Nat.le_induction with
  | base => exact h0
  | succ j hj ih =>
    rw [pow_succ]
    calc
      2*(j+1+K+1) ≤ 2*(j+K+1)*2 := by omega
      _ ≤ 2^j*2 := Nat.mul_le_mul_right _ ih

theorem large_j (j : ℕ) (hj : 40≤j) : 2*(j+2^32+1)≤2^j :=
  double_growth (2^32) j (by norm_num) hj

theorem enough_exponent (j m : ℕ) (hj : 40≤j)
    (hs : Squarefree m) (hm : m≤2^(16*2^j)) :
    j+m.primeFactors.card≤2^j-1 := by
  let s := m.primeFactors.filter (fun q => q < 2^32)
  let t := m.primeFactors.filter (fun q => ¬ q < 2^32)
  have hc : s.card+t.card=m.primeFactors.card := by
    exact Finset.card_filter_add_card_filter_not (s := m.primeFactors) _
  have hsle : s.card≤2^32 := by
    rw [← Finset.card_range (2^32)]
    apply Finset.card_le_card
    intro q hq
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
  have htbound : (2^32)^t.card ≤ ∏ q ∈ t, q := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro q hq
    exact Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
  have hsub : t⊆m.primeFactors := Finset.filter_subset _ _
  have hdiv : (∏ q ∈ t, q) ∣ m := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hne : m≠0 := hs.ne_zero
  have ht : (2^32)^t.card≤m := htbound.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv)
  have hpow : 2^(32*t.card)≤2^(16*2^j) := by
    rw [pow_mul]
    exact ht.trans hm
  have hexp : 32*t.card≤16*2^j := (Nat.pow_le_pow_iff_right (by decide)).mp hpow
  have hlarge := large_j j hj
  omega

theorem refactorable_of_squarefree (j m : ℕ) (hj : 40≤j)
    (ho : Odd m) (hs : Squarefree m) (hm : m≤2^(16*2^j)) :
    (2^(2^j-1)*m).divisors.card ∣ 2^(2^j-1)*m := by
  have hpow : 0<2^j := by positivity
  have ha : 2^j-1+1=2^j := by omega
  have hcop : (2^(2^j-1)).Coprime m := (Nat.coprime_two_left.mpr ho).pow_left _
  have hcard : m.divisors.card=2^m.primeFactors.card := by
    rw [Nat.card_divisors hs.ne_zero]
    trans ∏ q ∈ m.primeFactors, 2
    · apply Finset.prod_congr rfl
      intro q hq
      rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)]
    · simp
  have hp : (2^(2^j-1)).divisors.card=2^j := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by decide : Nat.Prime 2), ha]
  rw [hcop.card_divisors_mul, hcard, hp, ← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (enough_exponent j m hj hs hm)) m
end ZelinskyTau
