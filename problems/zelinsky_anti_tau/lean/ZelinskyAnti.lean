module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

namespace Zelinsky

open Finset

def tau (n : ℕ) := n.divisors.card
def antiCount (n : ℕ) := ((Icc 1 n).filter (fun k => k.Coprime (tau k))).card
def refCount (n : ℕ) := ((Icc 1 n).filter (fun k => tau k ∣ k)).card

theorem odd_squarefree_anti (k : ℕ) (hk : k ≠ 0) (ho : Odd k) (hs : Squarefree k) :
    k.Coprime (tau k) := by
  have he : tau k = 2^k.primeFactors.card := by
    unfold tau
    rw [Nat.card_divisors hk]
    calc
      _ = ∏ p ∈ k.primeFactors, (2:ℕ) := by
        apply prod_congr rfl
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)]
      _ = _ := by simp
  rw [he]
  exact ho.coprime_two_right.pow_right _


end Zelinsky
