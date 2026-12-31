module

public import problems.degiorgi_cartesian_area.lean.SourceStatement
public import problems.degiorgi_cartesian_area.lean.AreaSupportMatrix

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal

/-- The functional as printed by De Giorgi, using all positive-order minors. -/
noncomputable def literalCost {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (g u : DomainPoint n → TargetPoint k) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (literalArea (derivativeMat u x) + ‖u x - g x‖) ∂ballMeasure c R

theorem literalCost_eq_cartesianCost {n k : ℕ} (hCB : GramCauchyBinet n k)
    (c : DomainPoint n) (R : ℝ) (g u : DomainPoint n → TargetPoint k) :
    literalCost c R g u = cartesianCost c R g u := by
  simp only [literalCost, cartesianCost, literalArea_eq_cartesianArea hCB]

/-- The original conjecture asks for attainment of the minimum over C¹ maps, with
all positive-order minors in the area. A.e. boundedness is the L∞ convention. -/
def LiteralDeGiorgiConjecture : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∃ σ : ℝ, 0 < σ ∧
    ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
      ∀ g : DomainPoint n → TargetPoint k,
        AEStronglyMeasurable g (ballMeasure c R) →
        (∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) →
        ∃ u : DomainPoint n → TargetPoint k,
          ContDiffOn ℝ 1 u (domainBall c R) ∧
          ∀ v : DomainPoint n → TargetPoint k,
            ContDiffOn ℝ 1 v (domainBall c R) → literalCost c R g u ≤ literalCost c R g v

/-- The verified stronger finite-cost determinant statement implies the literal
source statement, by the classical Cauchy–Binet identity. -/
theorem literal_of_cartesian (hCB : ∀ n k, GramCauchyBinet n k)
    (h : CartesianAreaConjecture) : LiteralDeGiorgiConjecture := by
  intro n k hn hk
  obtain ⟨σ,hσ,h⟩ := h n k hn hk
  refine ⟨σ,hσ,?_⟩
  intro c R hR g hg hbound
  obtain ⟨u,hu,_hf,hmin⟩ := h c R hR g hg hbound
  exact ⟨u,hu,fun v hv => by simpa only [literalCost_eq_cartesianCost (hCB n k)] using hmin v hv⟩

end DeGiorgiCartesian
