module

public import Mathlib

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

/-! # The crossing ratio of two independent copies of a nonnegative random variable -/

namespace FeldheimRate

/-- `P(X + Y ≥ 2z and min(X,Y) ≤ z)` for independent `X, Y` with law `μ`. -/
noncomputable def num (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (μ.prod μ).real {p : ℝ × ℝ | 2 * z ≤ p.1 + p.2 ∧ min p.1 p.2 ≤ z}

/-- `P(X + Y ≥ 2z and min(X,Y) ≥ z)` for independent `X, Y` with law `μ`. -/
noncomputable def den (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (μ.prod μ).real {p : ℝ × ℝ | 2 * z ≤ p.1 + p.2 ∧ z ≤ min p.1 p.2}

/-- The crossing ratio. -/
noncomputable def ratio (μ : Measure ℝ) (z : ℝ) : ℝ := num μ z / den μ z

/-- The tail `P(X ≥ z)`. -/
noncomputable def tail (μ : Measure ℝ) (z : ℝ) : ℝ := μ.real (Ici z)

/-- The cumulative hazard `-log P(X ≥ z)`. -/
noncomputable def hazard (μ : Measure ℝ) (z : ℝ) : ℝ := -Real.log (tail μ z)

end FeldheimRate
