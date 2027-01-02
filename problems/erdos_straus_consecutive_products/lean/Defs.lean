module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

namespace ErdosStrausProducts

open Finset
open scoped BigOperators

/-- Product of the k consecutive integers immediately after n. -/
def blockProd (n k : ℕ) : ℕ := ∏ i ∈ range k, (n + i + 1)

/-- The part of x supported on primes strictly less than k. -/
def smallPart (k x : ℕ) : ℕ :=
  ∏ p ∈ (x.primeFactors.filter (· < k)), p ^ (x.factorization p)

/-- The complementary part of x supported on primes at least k. -/
def largePart (k x : ℕ) : ℕ :=
  ∏ p ∈ (x.primeFactors.filter (k ≤ ·)), p ^ (x.factorization p)

/-- Rosser–Schoenfeld (1962), Theorem 1, (3.2), weakened from strict to nonstrict. -/
def RosserSchoenfeld : Prop :=
  ∀ k : ℕ, 1 < k →
    (((Finset.range (k+1)).filter Nat.Prime).card : ℝ) ≤
      (k : ℝ) / Real.log k * (1 + 3 / (2 * Real.log k))

end ErdosStrausProducts
