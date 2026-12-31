module

public import problems.degiorgi_cartesian_area.lean.VariationalTheoremCore
public import problems.degiorgi_cartesian_area.lean.GradientBootstrap
public import problems.degiorgi_cartesian_area.lean.GradientBootstrapTest
public import problems.degiorgi_cartesian_area.lean.SourceStatementLiteral

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

/-- All the explicit classical external facts not reproved in this formalization.
The nonlinear minimizer, uniformly small gradient, global area calibration, and
attainment are NOT assumed. For the linear estimates all constants are fixed by
the dimensions and p before any ball is introduced. See the individual input
structures and README for the exact statements and references. -/
structure ClassicalDeGiorgiInputs : Prop where
  variational : BaseAnalyticInputs
  gradient : ∀ n k : ℕ, 0 < n → 0 < k →
    ∃ C > 0, GradientAnalyticInputs n k (ENNReal.ofReal (proofExponent n)) C
  gram : ∀ n k, GramCauchyBinet n k

/-- De Giorgi's full Cartesian-area small-data conjecture for every positive
source and target dimension, in the stronger finite-cost determinant form.
Every new nonlinear step is proved, relative solely to the explicit
standard analytic inputs. -/
theorem degiorgi_cartesian_area (I : ClassicalDeGiorgiInputs) :
    CartesianAreaConjecture := by
  apply cartesian_area_from_bootstrap I.variational
  intro n k hn hk
  obtain ⟨C,hC,hI⟩ := I.gradient n k hn hk
  let p := ENNReal.ofReal (proofExponent n)
  have hp : (2 : ℝ≥0∞) ≤ p := by
    change (2 : ℝ≥0∞) ≤ ENNReal.ofReal (proofExponent n)
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    rw [← htwo]
    apply ENNReal.ofReal_le_ofReal
    unfold proofExponent
    have h : 0 ≤ (n:ℝ) := by positivity
    linarith
  have hpn : (n : ℝ≥0∞) < p := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by unfold proofExponent; positivity)).2
      (by unfold proofExponent; linarith)
  have hpt : p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨C,hC,?_⟩
  obtain ⟨K,hK,hB⟩ := uniform_gradient_bound hI hn hp hpn hpt hC
  refine ⟨K,hK,?_⟩
  intro c R σ e u H hR hσ he hCe he1 hu hub hPDE
  exact hB c R σ e hR hσ he he1 hCe u H hu hub hPDE

/-- The actual printed squared-minor formulation (De Giorgi 1992,
Conjecture 1, p. 34), including all n,k>0, arbitrary balls, measurable bounded
data, and the unconstrained C¹ competitor class. -/
theorem degiorgi_literal_conjecture (I : ClassicalDeGiorgiInputs) :
    LiteralDeGiorgiConjecture :=
  literal_of_cartesian I.gram (degiorgi_cartesian_area I)

#print axioms degiorgi_cartesian_area
#print axioms degiorgi_literal_conjecture
#print axioms scalarTest_nontrivial

end DeGiorgiCartesian
