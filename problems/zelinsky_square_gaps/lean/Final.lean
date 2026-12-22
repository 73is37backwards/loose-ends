module

public import problems.zelinsky_square_gaps.lean.Assembly
public import problems.zelinsky_square_gaps.lean.OddSquarefreeInterval

@[expose] public section

namespace ZelinskyTau
theorem conjecture30_literal : ∃ N : ℕ, ∀ n≥N, ∃ t : ℕ,
    n^2<t ∧ t<(n+1)^2 ∧ t.divisors.card∣t :=
  conjecture30_of_interval OddSquarefreeInterval.odd_squarefree_interval
#print axioms conjecture30_literal
end ZelinskyTau
