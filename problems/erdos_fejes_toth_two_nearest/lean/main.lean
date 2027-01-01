module
public import problems.erdos_fejes_toth_two_nearest.lean.Boundary
public import problems.erdos_fejes_toth_two_nearest.lean.Extrema
public import problems.erdos_fejes_toth_two_nearest.lean.Riesz
@[expose] public section

namespace EFTNearest

open Filter
open scoped BigOperators Topology

/-- Erdős–Fejes Tóth 1956, p. 189, first conjecture. The two published
packing facts are the variable-radius inequality (4) and the equal-radius
closest-pair asymptotic (1). -/
theorem erdos_fejes_toth_two_nearest (D : Set Point) (T : ℝ)
    (J : JordanArea D T) (packing : SquarePackingPremise)
    (pairLimit : PublishedPairLimit D T) :
    Tendsto (fun n : ℕ => nearestExtremum D n / Real.sqrt n) atTop
      (𝓝 (Real.sqrt (2 * T / Real.sqrt 3))) := by
  exact nearest_limit_of_bounds D T (nearest_upper_eventually packing J)
    (separationLower_of_pairLimit D T J.area_pos pairLimit)

/-- Erdős–Fejes Tóth 1956, p. 189, second question, specifically the
explicitly open case k=3. The length is the infimum over distinct ordered
triples, then the supremum over all n-point configurations. -/
theorem erdos_fejes_toth_three_point_path (D : Set Point) (T : ℝ)
    (J : JordanArea D T) (packing : SquarePackingPremise)
    (pairLimit : PublishedPairLimit D T) :
    Tendsto (fun n : ℕ => Real.sqrt n * path3Extremum D n) atTop
      (𝓝 (2 * Real.sqrt (2 * T / Real.sqrt 3))) := by
  exact path3_limit_of_bounds D T (nearest_upper_eventually packing J)
    (separationLower_of_pairLimit D T J.area_pos pairLimit)

/-- The area-zero cases require only outer square content and compactness.
For finite domains the real supremum of an empty configuration space is
zero; for infinite domains these are the usual supremal extremal limits. -/
theorem erdos_fejes_toth_zero_area (D : Set Point) (hD : IsCompact D)
    (hout : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ q : Fin m → Square,
      (∀ x ∈ D, ∃ j, x ∈ (q j).set) ∧ (∑ j, (q j).side^2) ≤ ε)
    (packing : SquarePackingPremise) :
    Tendsto (fun n : ℕ => nearestExtremum D n / Real.sqrt n) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * path3Extremum D n) atTop (𝓝 (0 : ℝ)) := by
  have H : UniformUpper D 0 := nearest_upper_eventually_of_outer packing hD (by norm_num)
    (fun ε he => by simpa using hout ε he)
  exact ⟨nearest_limit_zero D H, path3_limit_zero D H⟩

end EFTNearest
