module
public import problems.erdos_nathanson_squarefree_oscillation.lean.ReservoirModel
public import problems.erdos_nathanson_squarefree_oscillation.lean.Sparsity
@[expose] public section
namespace SquarefreeOscillation

/-- A host with balanced h-tuples contains a sparse reservoir.
    The two explicit inputs are the unrestricted published ET/ENT model and Janson's inequality. -/
theorem reservoir_for_dense_host {h : ℕ} (hh : 2 ≤ h) {E : Set ℕ} (rich : BalancedRich h E)
    (J : JansonHalf) (ET : PublishedETModel h) : ∃ X : Set ℕ, X ⊆ E ∧ Reservoir h X := by
  obtain ⟨X,hXE,hr,hi,hb,hu⟩ := restricted_sample_exists hh rich J ET
  exact ⟨X,hXE,hr,hi,hb,sparsity_of_log_reps h X hh hu⟩

end SquarefreeOscillation
