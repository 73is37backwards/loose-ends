module

public import problems.degiorgi_cartesian_area.lean.AreaSupportBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal

/-- The Euclidean domain and target in the original conjecture. -/
abbrev DomainPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev TargetPoint (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- An open Euclidean ball with its actual restricted Lebesgue measure. -/
noncomputable def domainBall {n : ℕ} (c : DomainPoint n) (R : ℝ) : Set (DomainPoint n) := Metric.ball c R
noncomputable def ballMeasure {n : ℕ} (c : DomainPoint n) (R : ℝ) : Measure (DomainPoint n) :=
  volume.restrict (domainBall c R)

/-- Coordinates of the ordinary Fréchet derivative, with target index first. -/
noncomputable def derivativeMat {n k : ℕ} (u : DomainPoint n → TargetPoint k)
    (x : DomainPoint n) : AreaMat n k :=
  WithLp.toLp 2 (fun p => (fderiv ℝ u x (PiLp.single 2 p.2 1)) p.1)

@[simp] theorem derivativeMat_apply {n k : ℕ} (u : DomainPoint n → TargetPoint k)
    (x : DomainPoint n) (i : Fin k) (j : Fin n) :
    derivativeMat u x (i,j) = (fderiv ℝ u x (PiLp.single 2 j 1)) i := rfl

/-- Cartesian area plus absolute-value fidelity, with infinite costs retained. -/
noncomputable def cartesianCost {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (g u : DomainPoint n → TargetPoint k) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (cartesianArea (derivativeMat u x) + ‖u x - g x‖) ∂ballMeasure c R

/-- De Giorgi (1992), Conjecture 1, p. 34: positive smallness depending only
on the two dimensions, attainment among C¹ maps on every open ball, with no
boundary condition on competitors. The determinant form of the area equals
the square root of one plus the sum of squares of all positive-order minors. -/
def CartesianAreaConjecture : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∃ σ : ℝ, 0 < σ ∧
    ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
      ∀ g : DomainPoint n → TargetPoint k,
        AEStronglyMeasurable g (ballMeasure c R) →
        (∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) →
        ∃ u : DomainPoint n → TargetPoint k,
          ContDiffOn ℝ 1 u (domainBall c R) ∧
          cartesianCost c R g u < ⊤ ∧
          ∀ v : DomainPoint n → TargetPoint k,
            ContDiffOn ℝ 1 v (domainBall c R) →
            cartesianCost c R g u ≤ cartesianCost c R g v

end DeGiorgiCartesian
