module
public import problems.erdos_sarkozy_divisor_constant.lean.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- Natural cutoff corresponding to a fixed power dilation. -/
noncomputable def dilate (δ:ℝ) (n:ℕ) : ℕ := ⌊(n:ℝ)^(1+δ)⌋₊

/-- Prime inclusion weights for the LCM-constrained amplifier. -/
noncomputable def dilationWeight (β lam:ℝ) (n p:ℕ) : ℝ :=
  min 1 (lam*exp (β*(ell n-ell p))/(p:ℝ))

/-- Uniform lower coefficient in the pointwise generalized-divisor problem,
with no divergence condition on the arbitrary set A. -/
def PointwiseLower (δ c:ℝ) : Prop :=
  ∀ b<c, ∃ R:ℝ, 1<R ∧ ∀ (n:ℕ) (A:Set ℕ), 2≤n → R<H A n →
    b*(log (H A n))^2≤log (D A (dilate δ n):ℝ)

/-- Upper family at the sharp square-root-loglog scale. The sets are finite,
and may vary with the argument n. -/
def PointwiseUpper (δ:ℝ) : Prop :=
  ∀ κ>0,∀ ε>0,∀ᶠ n in atTop,∃ A:Set ℕ, A⊆↑(Icc 1 n) ∧
    |log (H A n)/sqrt (ell n)-2*κ|<ε ∧
    log (D A (dilate δ n):ℝ)/ell n≤κ^2+ε

end ErdosSarkozySharp
