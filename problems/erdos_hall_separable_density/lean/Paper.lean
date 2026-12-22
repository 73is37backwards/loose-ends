module

public import problems.erdos_hall_separable_density.lean.Main
public import problems.erdos_hall_separable_density.lean.RealCutoff
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

namespace ErdosHall
open Filter
open scoped Topology Asymptotics
noncomputable section

/-- The counting function A(x) from the manuscript. -/
def separableCount (x : ℝ) : ℕ := realPrefixCount {n | separable n} x

/-- Literal real-cutoff form of Theorem 1. -/
theorem erdos_hall_A_ratio (hMT : MTInput) (hW : MertensWeighted)
    (hS : MertensRecip) (hP : MertensProd) :
    Tendsto (fun x : ℝ => (separableCount x : ℝ) / x) atTop (𝓝 0) :=
  hasDensity_realCutoff (erdos_hall_separable_density hMT hW hS hP)

/-- Equivalent little-o form A(x) = o(x). -/
theorem erdos_hall_A_littleO (hMT : MTInput) (hW : MertensWeighted)
    (hS : MertensRecip) (hP : MertensProd) :
    (fun x : ℝ => (separableCount x : ℝ)) =o[atTop] (fun x : ℝ => x) := by
  have hz : ∀ᶠ x : ℝ in atTop, x = 0 → (separableCount x : ℝ) = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx hzero
    linarith
  exact (Asymptotics.isLittleO_iff_tendsto' hz).2 (erdos_hall_A_ratio hMT hW hS hP)

#print axioms erdos_hall_A_ratio
#print axioms erdos_hall_A_littleO
end
end ErdosHall
