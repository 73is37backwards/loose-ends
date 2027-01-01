module
public import problems.kucheriaviy_log_density.lean.RankDefinitions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), f (n-j) * g j

def geomPMF (r : ℝ) (k : ℕ) : ℝ := (1-r)*r^k

def normalizer {d : ℕ} (q : Fin d → ℝ) : ℝ := ∏ i, (1-q i)⁻¹

def normalizedRank {d : ℕ} (q : Fin d → ℝ) (k : ℕ) : ℝ :=
  rankMass q k / normalizer q

end
end Kucheriaviy.WeightedSperner
