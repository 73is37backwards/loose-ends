module
public import problems.dense_cyclic_sums.lean.NearPerfect
public import problems.dense_cyclic_sums.lean.MarkedBudgetComplete

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

/-- Lu–Wang–Zhang, arXiv:2612.44549v1, Conjecture 8.13. Indexed occurrences
may repeat, the set Y is arbitrary, and the sums are not prescribed. All new
fractional matching, high-multiplicity rounding, and absorption steps are
proved in the imported modules. The five arguments are precisely the
published general LP duality, Kahn, bounded differences, the original paper's
partner-pair lemma for ordinary distinct-label sets, and the uniform robust
bipartite template. -/
theorem lu_wang_zhang_conjecture813
    (LP : GlobalFractionalDuality) (Kahn : GenericKahn)
    (McDiarmid : GlobalMcDiarmid) (Partner : SourcePartnerLemma)
    (Template : UniformMontgomeryTemplateInputs.{0}) :
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 0 < k → k < n →
    ∀ x : Fin k → ZMod n, ∀ Y : Finset (ZMod n), Y.card=k →
      (1/2+ε)*(n:ℝ) ≤ ((univ.image x).card:ℝ) →
      ∃ y : Fin k → ZMod n, Function.Injective y ∧ univ.image y=Y ∧
        Function.Injective (fun i => x i+y i) :=
  conjecture813_from_construction McDiarmid (nearPerfectDensity_proved LP Kahn)
    (fun ε hε => uniform_nearfull_from_marked Partner Template marked_budget_completion
      ε (ε/8) hε (by positivity))

end DenseCyclicSums
