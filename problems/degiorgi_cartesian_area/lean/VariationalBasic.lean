module

public import problems.degiorgi_cartesian_area.lean.SourceStatement
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The coordinates of the weak second derivative. -/
abbrev HessMat (n k : ℕ) := EuclideanSpace ℝ (Fin k × Fin n × Fin n)

/-- Actual functions and their weak first derivative representatives. -/
structure SobolevField (n k : ℕ) where
  value : DomainPoint n → TargetPoint k
  grad : DomainPoint n → AreaMat n k

/-- Smooth scalar tests compactly supported within the open ball. -/
def ScalarTest {n : ℕ} (c : DomainPoint n) (R : ℝ) (φ : DomainPoint n → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ domainBall c R

/-- Distributional gradient, defined by componentwise integration by parts. -/
def WeakGrad {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (u : DomainPoint n → TargetPoint k) (du : DomainPoint n → AreaMat n k) : Prop :=
  ∀ (i : Fin k) (j : Fin n) (φ : DomainPoint n → ℝ), ScalarTest c R φ →
    (∫ x, u x i * fderiv ℝ φ x (PiLp.single 2 j 1) ∂ballMeasure c R) =
      -(∫ x, du x (i,j) * φ x ∂ballMeasure c R)

/-- Distributional Hessian, again by componentwise integration by parts. -/
def WeakHess {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (du : DomainPoint n → AreaMat n k) (dd : DomainPoint n → HessMat n k) : Prop :=
  ∀ (i : Fin k) (j l : Fin n) (φ : DomainPoint n → ℝ), ScalarTest c R φ →
    (∫ x, du x (i,j) * fderiv ℝ φ x (PiLp.single 2 l 1) ∂ballMeasure c R) =
      -(∫ x, dd x (i,j,l) * φ x ∂ballMeasure c R)

/-- Concrete W¹,p and W²,p membership of the given representatives. -/
def W1 {n k : ℕ} (c : DomainPoint n) (R : ℝ) (p : ℝ≥0∞) (u : SobolevField n k) : Prop :=
  MemLp u.value p (ballMeasure c R) ∧ MemLp u.grad p (ballMeasure c R) ∧
    WeakGrad c R u.value u.grad

def W2 {n k : ℕ} (c : DomainPoint n) (R : ℝ) (p : ℝ≥0∞) (u : SobolevField n k)
    (H : DomainPoint n → HessMat n k) : Prop :=
  W1 c R p u ∧ MemLp H p (ballMeasure c R) ∧ WeakHess c R u.grad H

/-- Euclidean norm of a measurable vector/matrix/tensor field in Lᵖ. -/
noncomputable def normP {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (c : DomainPoint n) (R : ℝ) (p : ℝ≥0∞) (f : DomainPoint n → E) : ℝ :=
  (eLpNorm f p (ballMeasure c R)).toReal

/-- The variational equation against all actual W¹,² test fields. -/
def WeakEuler {n k : ℕ} (c : DomainPoint n) (R : ℝ) (DF : AreaMat n k → AreaMat n k)
    (u : SobolevField n k) (h : DomainPoint n → TargetPoint k) : Prop :=
  ∀ φ : SobolevField n k, W1 c R 2 φ →
    (∫ x, ⟪DF (u.grad x), φ.grad x⟫_ℝ + ⟪h x, φ.value x⟫_ℝ ∂ballMeasure c R) = 0

/-- Smoothed fidelity and its explicit gradient in the target variable. -/
noncomputable def smoothFidelity {k : ℕ} (ε : ℝ) (a b : TargetPoint k) : ℝ :=
  Real.sqrt (ε^2 + ‖a - b‖^2)
noncomputable def fidelityGradient {k : ℕ} (ε : ℝ) (a b : TargetPoint k) : TargetPoint k :=
  (smoothFidelity ε a b)⁻¹ • (a - b)

/-- The energy of the regularized Sobolev problem. -/
noncomputable def regularizedCost {n k : ℕ} (c : DomainPoint n) (R ε : ℝ)
    (F : AreaMat n k → ℝ) (g : DomainPoint n → TargetPoint k) (u : SobolevField n k) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (F (u.grad x) + smoothFidelity ε (u.value x) (g x)) ∂ballMeasure c R

end DeGiorgiCartesian
