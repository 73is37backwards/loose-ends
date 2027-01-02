module

public import problems.sullivan_watling_divisibility.lean.DivPairsResults
public import problems.sullivan_watling_divisibility.lean.DivPairsInfinite
public import problems.sullivan_watling_divisibility.lean.MeanComplete

@[expose] public section

namespace DivPairs

theorem infinite65 : ∀ B : ℕ, ∃ N : ℕ, B<N ∧ N<2*v N :=
  infinite65_of_cert (by rw [cert65_exact]; decide)

theorem infinite66_seven : ∀ B : ℕ, ∃ N : ℕ, B<N ∧ ¬7∣N ∧ 9*N<20*v N :=
  infinite66_of_cert_seven (by rw [cert66_exact]; decide)

theorem infinite66 : ∀ B : ℕ, ∃ N : ℕ, B<N ∧ ¬420∣N ∧ 9*N<20*v N :=
  infinite66_of_cert (by rw [cert66_exact]; decide)

end DivPairs
