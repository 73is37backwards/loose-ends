module

public import problems.sullivan_watling_divisibility.lean.DivPairsCountFinal
public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalChunks

@[expose] public section

namespace DivPairs
theorem certQ_agreement (M skip : ℕ) : certQ M skip = DivPairsFast.certQ M skip := rfl
theorem cert65_exact : cert 800 0 = 500773952877582 :=
  (cert_eq_Q 800 0).trans ((certQ_agreement 800 0).trans DivPairsFast.certQ800_exact)

theorem cert66_exact : cert 200 7 = 453165209475257 :=
  (cert_eq_Q 200 7).trans ((certQ_agreement 200 7).trans DivPairsFast.certQ200_exact)

theorem refutation65 : 0<N65 ∧ N65<2*v N65 :=
  counter65_of_cert (by rw [cert65_exact]; decide)

theorem refutation66 : 0<N66 ∧ ¬420∣N66 ∧ 9*N66<20*v N66 :=
  counter66_of_cert (by rw [cert66_exact]; decide)

theorem not_conjecture65 : ¬ (∀ N : ℕ, 0<N → 2*v N<N) := by
  intro h
  exact Nat.not_lt_of_ge (Nat.le_of_lt refutation65.2) (h N65 refutation65.1)

theorem not_conjecture66 : ¬ (∀ N : ℕ, 0<N → 9*N<20*v N → 420∣N) := by
  intro h
  exact refutation66.2.1 (h N66 refutation66.1 refutation66.2.2)
end DivPairs
