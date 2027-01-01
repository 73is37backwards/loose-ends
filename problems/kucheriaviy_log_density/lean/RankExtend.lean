module
public import problems.kucheriaviy_log_density.lean.DistributionDefs
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
def rankExtend (f : ℕ → ℝ) (k : ℤ) : ℝ := if 0 ≤ k then f k.toNat else 0
end
end Kucheriaviy.WeightedSperner
