module

public import Mathlib

/-!
# The weighted Hardy inequality on a finite interval

Definitions: the best constant `hardyConst p θ a b` in
`∫_a^b (x⁻¹ ∫_a^x f)^p x^θ dx ≤ C ∫_a^b f^p x^θ dx`, the function `P` of the Riccati equation of the
extremal, and its passage time `T`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HardyInterval

/-- The left side of the weighted Hardy inequality on `(a, b)`. -/
noncomputable def hardyLeft (p θ a b : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ioo a b, ((∫⁻ t in Ioo a x, f t) / ENNReal.ofReal x) ^ p * ENNReal.ofReal (x ^ θ)

/-- The right side of the weighted Hardy inequality on `(a, b)`, without the constant. -/
noncomputable def hardyRight (p θ a b : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ioo a b, f x ^ p * ENNReal.ofReal (x ^ θ)

/-- The best constant in the weighted Hardy inequality on `(a, b)`. -/
noncomputable def hardyConst (p θ a b : ℝ) : ℝ≥0∞ :=
  sInf {C | ∀ f : ℝ → ℝ≥0∞, Measurable f → hardyLeft p θ a b f ≤ C * hardyRight p θ a b f}

/-- The function `μ - κ s + (p - 1) s ^ q`, where `q = p / (p - 1)`. -/
noncomputable def P (p κ μ s : ℝ) : ℝ := μ - κ * s + (p - 1) * s ^ (p / (p - 1))

/-- The time in which `w' = -P(w)` passes from `∞` to `0`. -/
noncomputable def T (p κ μ : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), (P p κ μ s)⁻¹

end HardyInterval
