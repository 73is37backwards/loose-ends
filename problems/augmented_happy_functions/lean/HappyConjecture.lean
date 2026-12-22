module

public import problems.augmented_happy_functions.lean.Assembly
public import problems.augmented_happy_functions.lean.HappyGap
public import problems.augmented_happy_functions.lean.HappyAdjacent

@[expose] public section

namespace Happy
open Function Finset

theorem gap_reduction_total {b c : ℕ} (hb : 3≤b) (hbo : b%2=1) :
    GapReduce (S b c) := by
  intro x y hxy
  exact gap_reduce hb hbo hxy

theorem adjacent_reduction_total {b c : ℕ} (hb : 3≤b) (hbo : b%2=1) :
    AdjacentToPair (S b c) (c+2*(b-1)+1) := by
  intro a p q hp hpq hpar
  have hqp : (q-p)%2=1 := by omega
  obtain ⟨n,m,k,hy,hx⟩:=adjacent_to_pair (a:=a) hb hbo hpq hqp hp
  exact ⟨_,word_two_steps_shift (S b c) n m k,Or.inr ⟨hx,hy⟩⟩

/-- Conjecture 3.3 of Baker Swart et al. (2017), equivalently Conjecture 2.3
of their 2014 preprint, with the digit-square function on the literal base-b
digits. Every cycle point admits arbitrarily long runs of consecutive
positive integers attracted to it. -/
theorem swart_beck_conjecture {b c u : ℕ} (hb : 3≤b) (hbo : b%2=1) (hco : c%2=1)
    (hu : 0<u) (hper : ∃ k : ℕ, 0<k ∧ (S b c)^[k] u=u) (N : ℕ) :
    ∃ n : ℕ, 0<n ∧ ∀ t<N, ∃ j : ℕ, (S b c)^[j] (n+t)=u :=
  arbitrarily_long_of_reductions (by omega) hbo hco hu hper
    (gap_reduction_total hb hbo) (adjacent_reduction_total hb hbo) N

/-- Equivalent finite-set formulation with a common shift and common iterate
count to a point on the desired cycle. -/
theorem finite_cycle_good {b c u : ℕ} (hb : 3≤b) (hbo : b%2=1) (hco : c%2=1)
    (hu : 0<u) (hper : ∃ k : ℕ, 0<k ∧ (S b c)^[k] u=u) (T : Finset ℕ) :
    ∃ n k : ℕ, ∀ t∈T, ∃ j : ℕ, (S b c)^[j] u=(S b c)^[k] (t+n) :=
  finite_cycle_of_reductions (by omega) hbo hco hu hper
    (gap_reduction_total hb hbo) (adjacent_reduction_total hb hbo) T

end Happy
