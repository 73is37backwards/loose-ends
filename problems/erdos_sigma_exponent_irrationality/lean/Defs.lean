module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
@[expose] public section

/-! Definitions for Erdős's 1957 divisor-sum exponent question.
    Index `n` represents the positive integer `n+1`. -/
namespace ErdosSigmaExponent

open Finset

def sig (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

def expn (n : ℕ) : ℕ := n + 1 + sig (n + 1)

def coeff (k : ℕ) : ℕ := ((range k).filter (fun n => expn n = k)).card

theorem index_le_expn (n : ℕ) : n + 1 ≤ expn n := by
  unfold expn; omega

theorem index_lt_expn (n : ℕ) : n < expn n := by
  have := index_le_expn n; omega

theorem coeff_le (k : ℕ) : coeff k ≤ k := by
  simpa [coeff] using card_filter_le (range k) (fun n => expn n = k)

/-- Pollack–Pomerance, *Paul Erdős and the Rise of Statistical Thinking in
Elementary Number Theory* (2013), Lemma 5 proof and Remark on pp. 5–6:
for any fixed positive integer M, M divides sigma(n) for density-one n. -/
def SigmaDivisibility : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ B : ℕ, N ≤ B →
    (((range B).filter (fun n => ¬ M ∣ sig (n + 1))).card : ℝ) ≤ ε * B

end ErdosSigmaExponent
