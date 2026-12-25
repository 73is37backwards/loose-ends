module

public import problems.steinerberger_sphere_sequence.lean.ActualBlock
public import problems.steinerberger_sphere_sequence.lean.Headline
public import problems.steinerberger_sphere_sequence.lean.QuasiUniform

@[expose] public section


noncomputable section
namespace SphereSequence
open Finset
open scoped ENNReal NNReal BigOperators

/-- A single explicitly defined injective sequence on S² has optimal-order
Riesz energy deficit for every prefix simultaneously for all 0<α<2. -/
theorem explicit_optimal_sphere_sequence :
    Function.Injective point ∧ ∀ a:ℝ, 0<a → a<2 → ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
      0 ≤ (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j)^a ∧
      (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (point i) (point j)^a ≤ C*(n:ℝ)^(1-a/2) :=
  simultaneous_of_block normalized_block_bound

/-- The second construction question in Steinerberger §15: a single
injective sequence, good uniformly in every prefix, not merely fixed-size
configurations. The sequence is not asserted to be greedy. -/
theorem steinerberger15 :
    ∃ p : ℕ → Sphere3, Function.Injective p ∧ ∃ C:ℝ, 0<C ∧ ∀ n:ℕ,
      (4/3:ℝ)*(n:ℝ)^2-C*Real.sqrt n ≤ ∑ i ∈ range n, ∑ j ∈ range n, dist (p i) (p j) :=
  ⟨point, point_injective, distance_of_simultaneous explicit_optimal_sphere_sequence⟩

#print axioms explicit_optimal_sphere_sequence
#print axioms steinerberger15
end SphereSequence

#print axioms SphereSequence.quasi_uniform_prefixes
