module

public import problems.zelinsky_cyclotomic.lean.FixedTau
public import problems.zelinsky_cyclotomic.lean.Sufficiency
public import problems.zelinsky_cyclotomic.lean.Necessity
public import problems.zelinsky_cyclotomic.lean.FiniteSupport
public import problems.zelinsky_cyclotomic.lean.Auxiliary

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Polynomial
namespace TauConstruction

variable {ι : Type*} (I : Finset ι) (m : ι → ℕ)

/-- Admissibility for a nonempty family of arbitrary positive indices, allowing repetitions. -/
def Admissible : Prop :=
  (∃ i ∈ I, m i = 1 ∨ IsPrimePow (m i)) ∨
    I.gcd m = 1 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ I.gcd m = p^k ∧
      ∃ i ∈ I, m i / p ^ (m i).factorization p ∣ (p - 1) / 2

/-- Nontrivial positive solution implies the exact arithmetic criterion. -/
theorem admissible_of_solution (hI : I.Nonempty) (hm : ∀ i ∈ I, 0 < m i)
    (h : ∃ n : ℕ, 1 < n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)) :
    Admissible I m := by
  by_cases hx : ∃ i ∈ I, m i = 1 ∨ IsPrimePow (m i)
  · exact Or.inl hx
  · right
    apply TauCyclotomic.product_necessary_explicit hI hm _ h
    intro i hi
    have hneg : ¬ (m i = 1 ∨ IsPrimePow (m i)) := fun hf => hx ⟨i, hi, hf⟩
    have hne : m i ≠ 1 := fun hh => hneg (Or.inl hh)
    have hpos := hm i hi
    exact ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ m i)).mp
      (fun hh => hneg (Or.inr hh))).one_lt_card

/-- The arithmetic criterion yields infinitely many positive solutions. -/
theorem infinite_of_admissible (hm : ∀ i ∈ I, 0 < m i) (h : Admissible I m) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)}.Infinite := by
  rcases h with ⟨i, hi, hindex⟩ | h
  · have hinf := (TauCyclotomic.classification (hm i hi)).2 hindex
    apply Set.Infinite.mono _ hinf
    intro n hn
    refine ⟨hn.1, hn.2.trans ?_⟩
    rw [productQ, Polynomial.eval_prod]
    exact Finset.dvd_prod_of_mem _ hi
  · exact product_sufficient_explicit I m hm h

/-- Complete classification for every finite nonempty family of positive cyclotomic indices. -/
theorem classification (hI : I.Nonempty) (hm : ∀ i ∈ I, 0 < m i) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)}.Infinite ↔
      Admissible I m := by
  refine ⟨fun h => ?_, infinite_of_admissible I m hm⟩
  obtain ⟨n, hn, hn1⟩ := Set.infinite_iff_exists_gt.mp h 1
  exact admissible_of_solution I m hI hm ⟨n, hn1, hn.2⟩

/-- The two possibilities are genuinely exhaustive: on the negative side the solution set is {1}. -/
theorem only_one_of_not_admissible (hI : I.Nonempty) (hm : ∀ i ∈ I, 0 < m i)
    (h : ¬ Admissible I m) :
    {n : ℕ | 0<n ∧ (n.divisors.card : ℤ) ∣ (productQ I m).eval (n : ℤ)} = {1} := by
  ext n
  constructor
  · intro hn
    have hn0 := hn.1
    by_contra hn1
    have hneq : n ≠ 1 := hn1
    exact h (admissible_of_solution I m hI hm ⟨n, by omega, hn.2⟩)
  · rintro rfl
    simp

end TauConstruction
