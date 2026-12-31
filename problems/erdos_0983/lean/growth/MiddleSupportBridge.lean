module
public import problems.erdos_0983.lean.growth.MiddleFactors
public import problems.erdos_0983.lean.Cells
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

theorem middle_smooth_primes {n B a:ℕ} (ha:a∈Icc 1 n) (h:a.maxPrimeFac≤B) :
    ∀ p∈a.primeFactors,p.Prime∧p≤B := by
  intro p hp
  have H := Nat.prime_of_mem_primeFactors hp
  exact ⟨H,(Nat.le_maxPrimeFac (by have := (mem_Icc.mp ha).1; omega) H
    (Nat.dvd_of_mem_primeFactors hp)).trans h⟩

theorem middle_smooth_prod {n a:ℕ}(ha:a∈Icc 1 n) :
    ∏ p∈a.primeFactors,p≤n :=
  (Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a)).trans (mem_Icc.mp ha).2

theorem middle_factor_card {n a:ℕ}(ha:a∈Icc 1 n) : a.primeFactors.card≤Nat.log 2 n :=
  (Erdos983Intermediate.Finite.primeFactors_card_le_log (mem_Icc.mp ha).1).trans (Nat.log_mono_right (mem_Icc.mp ha).2)

theorem middle_small_union_card {n B a b:ℕ}(ha:a∈Icc 1 n)(hb:b∈Icc 1 n) :
    (middleSmall B a∪middleSmall B b).card≤2*Nat.log 2 n := by
  have h₁ := (card_le_card (filter_subset (fun p=>p≤B) a.primeFactors)).trans
    (middle_factor_card ha)
  have h₂ := (card_le_card (filter_subset (fun p=>p≤B) b.primeFactors)).trans
    (middle_factor_card hb)
  have H := card_union_le (middleSmall B a) (middleSmall B b)
  change (middleSmall B a).card≤_ at h₁
  change (middleSmall B b).card≤_ at h₂
  omega

#print axioms middle_smooth_primes
#print axioms middle_smooth_prod
#print axioms middle_small_union_card
end Erdos983Intermediate.Growth
