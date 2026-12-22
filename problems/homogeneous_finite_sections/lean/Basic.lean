module

public import Mathlib

/-!
# Finite sections of integral operators with homogeneous kernels

Definitions for the norm on `L_p` of an interval of an integral operator with nonnegative kernel,
in the original (homogeneous) form and in the convolution form obtained with `x = exp s`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HomogeneousSections

/-- The norm on `L_p(I)` of the integral operator with kernel `K ≥ 0`: the least `C` such that
`‖∫_I K(·, y) f(y) dy‖_p ≤ C ‖f‖_p` for all measurable `f ≥ 0`. -/
noncomputable def opNorm (p : ℝ) (I : Set ℝ) (K : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  sInf {C | ∀ f : ℝ → ℝ≥0∞, Measurable f →
    (∫⁻ x in I, (∫⁻ y in I, ENNReal.ofReal (K x y) * f y) ^ p) ^ (1 / p) ≤
      C * (∫⁻ y in I, f y ^ p) ^ (1 / p)}

/-- The norm of the convolution operator with kernel `k` on `L_p(0, L)`. -/
noncomputable def convNorm (p : ℝ) (k : ℝ → ℝ) (L : ℝ) : ℝ≥0∞ :=
  opNorm p (Ioo 0 L) fun x y => k (x - y)

/-- Total mass of `k`. -/
noncomputable def mass (k : ℝ → ℝ) : ℝ := ∫ u, k u

/-- `∫ u² k - (∫ u k)² / ∫ k`, that is, mass times variance. -/
noncomputable def spread (k : ℝ → ℝ) : ℝ :=
  (∫ u, u ^ 2 * k u) - (∫ u, u * k u) ^ 2 / mass k

end HomogeneousSections
