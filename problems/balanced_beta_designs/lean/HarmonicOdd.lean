module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta

open Finset Real

private theorem odd_reciprocal_step (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ)/(2*(n : ℝ)+1) ≤ (log ((n : ℝ)+1)-log (n : ℝ))/2 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := Real.lt_log_one_add_of_pos (show 0 < (1 : ℝ)/n by positivity)
  have hRat : 2*(1/(n : ℝ))/(1/(n : ℝ)+2) = 2/(2*(n : ℝ)+1) := by field_simp; ring
  have hLog : log (1+1/(n : ℝ)) = log ((n : ℝ)+1)-log (n : ℝ) := by
    rw [show 1+1/(n : ℝ)=((n : ℝ)+1)/n by field_simp,
      Real.log_div (by positivity) hnR.ne']
  rw [hRat,hLog,show (2 : ℝ)/(2*(n : ℝ)+1)=2*(1/(2*(n : ℝ)+1)) by ring] at he
  linarith

private theorem odd_reciprocal_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Ico 1 N, (1 : ℝ)/(2*(j : ℝ)+1) ≤ (log (N : ℝ))/2 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n; simp
    · have h1 : 1 ≤ n := by omega
      rw [sum_Ico_succ_top h1]
      push_cast
      linarith [ih h1,odd_reciprocal_step n h1]

/-- The sum of reciprocal odd primes through `N` is at most `(log N)/2`.
Every odd prime is an odd integer; enlarge the image to the odd integers `2j+1` for
`1 ≤ j < N` and telescope the elementary logarithmic bound. -/
theorem odd_prime_reciprocal_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Icc 3 N).filter Nat.Prime, (1 : ℝ)/p ≤ (log (N : ℝ))/2 := by
  let Q : Finset ℕ := (Ico 1 N).image (fun j => 2*j+1)
  have hsub : (Icc 3 N).filter Nat.Prime ⊆ Q := by
    intro p hp
    simp only [mem_filter,mem_Icc] at hp
    obtain ⟨j,hj⟩ := (hp.2.odd_of_ne_two (by omega)).exists_bit1
    exact mem_image.mpr ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,hj.symm⟩
  calc
    _ ≤ ∑ p ∈ Q, (1 : ℝ)/p := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = ∑ j ∈ Ico 1 N, (1 : ℝ)/(2*(j : ℝ)+1) := by
      unfold Q
      rw [sum_image (by intro a ha b hb he; change 2*a+1=2*b+1 at he; omega)]
      push_cast
      rfl
    _ ≤ _ := odd_reciprocal_sum N hN

#print axioms odd_prime_reciprocal_log

end BalancedBeta
