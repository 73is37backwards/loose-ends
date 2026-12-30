module
public import problems.degiorgi_cartesian_area.lean.VariationalBasic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace DeGiorgiCartesian
open Set Metric
open scoped ContDiff

/-- Nonvacuity regression for the literal smooth compactly supported test
family: analytic smoothness (ω) would make this construction impossible. -/
theorem scalarTest_nontrivial {n : ℕ} (c : DomainPoint n) {R : ℝ} (hR : 0 < R) :
    ∃ φ : DomainPoint n → ℝ, ScalarTest c R φ ∧ φ c=1 := by
  let b : ContDiffBump c := ⟨R/4,R/2,by positivity,by linarith⟩
  refine ⟨b,⟨b.contDiff,b.hasCompactSupport,?_⟩,?_⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball (show R/2<R by linarith)
  · exact b.one_of_mem_closedBall (mem_closedBall_self (by positivity))

end DeGiorgiCartesian
