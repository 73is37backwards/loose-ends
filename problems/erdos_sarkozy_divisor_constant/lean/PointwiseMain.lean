module
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseLower
public import problems.erdos_sarkozy_divisor_constant.lean.PointUpper
public import problems.erdos_sarkozy_divisor_constant.lean.PointwiseCoefficientSharp
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- The best uniform coefficient is 1/4 for every fixed positive power dilation.
Every smaller coefficient works above a universal mass threshold; every larger
one fails for finite sets at all sufficiently large integer cutoffs. -/
theorem erdos_sarkozy_pointwise_sharp {δ:ℝ} (hδ:0<δ) :
    PointwiseLower δ (1/4) ∧ PointwiseUpper δ ∧
      ∀ b:ℝ,1/4<b→¬PointwiseLower δ b :=
  ⟨pointwise_lower_quarter hδ,pointwise_upper_unconditional hδ,
    fun _ hb=>no_larger_pointwise_lower (pointwise_upper_unconditional hδ) hb⟩

/-- Part IV, Problem 2; restated in the 1993 survey as Problem 12. -/
theorem erdos_sarkozy_partIV_problem2 :
    ∀ ω:ℝ,0<ω→∃ R:ℝ,1<R ∧ ∀ x:ℝ,2≤x→∀ A:Set ℕ,R<H A ⌊x⌋₊→
      (H A ⌊x⌋₊)^ω < (D A ⌊x^2⌋₊:ℝ) :=
  partIV_problem2_from_quarter (pointwise_lower_quarter (by norm_num : (0:ℝ)<1))

/-- Part IV, Problem 1: the proposed square-root-loglog scale suffices,
with the sharp first-order constant 2 sqrt Ω (strictly above the boundary). -/
theorem erdos_sarkozy_partIV_problem1_upper :
    ∀ Ω>0,∀ ε>0,∀ᶠ x:ℝ in atTop,∀ A:Set ℕ,
      (2*sqrt Ω+ε)*sqrt (log (log x))≤log (H A ⌊x⌋₊)→
        (log x)^Ω < (D A ⌊x^2⌋₊:ℝ) :=
  partIV_problem1_sufficient_from_quarter (pointwise_lower_quarter (by norm_num : (0:ℝ)<1))

/-- Every strictly smaller first-order constant fails at every sufficiently
large integer cutoff, even for finite sets. -/
theorem erdos_sarkozy_partIV_problem1_lower :
    ∀ Ω:ℝ,0<Ω→∀ ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∃ A:Set ℕ,A⊆↑(Icc 1 n) ∧
      (2*sqrt Ω-ε)*sqrt (ell n)<log (H A n) ∧
      (D A (n^2):ℝ)<(log (n:ℝ))^Ω :=
  partIV_problem1_necessary_from_upper (pointwise_upper_unconditional (by norm_num : (0:ℝ)<1))

#print axioms erdos_sarkozy_pointwise_sharp
#print axioms erdos_sarkozy_partIV_problem2
#print axioms erdos_sarkozy_partIV_problem1_upper
#print axioms erdos_sarkozy_partIV_problem1_lower
end ErdosSarkozySharp
