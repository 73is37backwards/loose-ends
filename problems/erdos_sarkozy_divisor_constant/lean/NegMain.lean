module
public import problems.erdos_sarkozy_divisor_constant.lean.NegMassFinal
public import problems.erdos_sarkozy_divisor_constant.lean.NegUpperAsymptotic
public import problems.erdos_sarkozy_divisor_constant.lean.NegScalar
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Finite counterexamples at every sufficiently large natural cutoff. Both
harmonic mass and maximal divisor count are controlled on the L log L scale. -/
theorem erdos_sarkozy_linear_counterfamily :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ LinearThresholdCounterfamily c C := by
  obtain ⟨c,hc,hlower⟩:=neg_harmonic_uniform_lower
  obtain ⟨C,hC,hupper⟩:=neg_divisor_uniform_upper
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hlower,hupper] with X hH hD
  let A:Finset ℕ:=negFamily X (negParamC X) (negParamB X) (negParamJ X)
  refine ⟨(↑A:Set ℕ),?_,hH,hD⟩
  intro a ha
  exact (mem_filter.mp ha).1

/-- Refutation of the stronger linear threshold suggested on p. 407 of
Part III: no threshold of the form c(ω) log log x suffices for all A. -/
theorem erdos_sarkozy_partIII_linear_refutation :
    ∃ ω:ℝ,0<ω ∧ ∀ t x₀:ℝ,∃ x:ℝ,x₀<x ∧ ∃ A:Set ℕ,A⊆↑(Icc 1 ⌊x⌋₊) ∧
      t*log (log x)<H A ⌊x⌋₊ ∧ (D A ⌊x⌋₊:ℝ)≤ω*H A ⌊x⌋₊ := by
  obtain ⟨c,C,hc,hC,h⟩:=erdos_sarkozy_linear_counterfamily
  exact linear_threshold_refutation_from_family hc hC h

#print axioms erdos_sarkozy_linear_counterfamily
#print axioms erdos_sarkozy_partIII_linear_refutation
end ErdosSarkozySharp
