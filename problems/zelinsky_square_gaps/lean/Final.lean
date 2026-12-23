module

public import problems.zelinsky_square_gaps.lean.Assembly
public import problems.zelinsky_square_gaps.lean.OddSquarefreeInterval

@[expose] public section

namespace ZelinskyTau
/-- The sufficient threshold in the manuscript is checked literally. -/
theorem conjecture30_explicit :
    ∀ n : ℕ, 2^(4*2^40)≤n → ∃ t : ℕ,
    n^2<t ∧ t<(n+1)^2 ∧ t.divisors.card∣t :=
  conjecture30_explicit_of_interval OddSquarefreeInterval.odd_squarefree_interval 40 le_rfl

theorem conjecture30_literal : ∃ N : ℕ, ∀ n≥N, ∃ t : ℕ,
    n^2<t ∧ t<(n+1)^2 ∧ t.divisors.card∣t :=
  conjecture30_of_interval OddSquarefreeInterval.odd_squarefree_interval
#print axioms conjecture30_literal
#print axioms conjecture30_explicit
end ZelinskyTau
