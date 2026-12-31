module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardGeometry

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

/-- A genuine W²,p field with its C¹ and continuous-gradient representatives on
the closed ball and homogeneous Neumann boundary condition. The boundary
condition therefore cannot be satisfied by changing values on the null sphere. -/
def NeumannState {n k : ℕ} (c : DomainPoint n) (R : ℝ) (p : ℝ≥0∞)
    (u : SobolevField n k) (H : DomainPoint n → HessMat n k) : Prop :=
  W2 c R p u H ∧ W1 c R 2 u ∧
  ContDiffOn ℝ 1 u.value (Metric.closedBall c R) ∧
  ContinuousOn u.grad (Metric.closedBall c R) ∧
  (∀ x ∈ domainBall c R, u.grad x = derivativeMat u.value x) ∧
  normalZero c R u.grad

/-- Ordinary Gauss--Green weak identity with homogeneous normal trace. -/
def GreenIdentity {n k : ℕ} (c : DomainPoint n) (R : ℝ)
    (P : DomainPoint n → AreaMat n k) (d : DomainPoint n → TargetPoint k) : Prop :=
  ∀ φ : SobolevField n k, W1 c R 2 φ →
    (∫ x, ⟪P x, φ.grad x⟫_ℝ + ⟪d x, φ.value x⟫_ℝ ∂ballMeasure c R) = 0

/-- Ordinary classical analytic inputs on balls for fixed finite `p > max(n,2)`.
The sole inverse is the linear homogeneous Neumann Poisson solver, with uniform
Hessian estimate (Grisvard, *Elliptic Problems in Nonsmooth Domains*,
Theorem 2.4.2.7, applied to the shifted Neumann problem, Fredholm on the
mean-zero subspace, then dilation). The other fields are standard Sobolev
operations (chain rule, Gauss--Green, compactness with lower semicontinuity,
Poincaré, and uniqueness of distributions). There is no nonlinear elliptic
existence, estimate, or regularity premise. -/
structure NeumannInputs (n k : ℕ) (p : ℝ≥0∞) (C : ℝ) : Prop where
  exponent : 2 ≤ p
  dimensionExponent : (n : ℝ≥0∞) < p
  finiteExponent : p ≠ ⊤
  poisson : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ f : DomainPoint n → TargetPoint k, MemLp f p (ballMeasure c R) →
    (∫ x, f x ∂ballMeasure c R) = 0 →
    ∃ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R p v H ∧ (∫ x, v.value x ∂ballMeasure c R) = 0 ∧
      (fun x => tensorTrace (H x)) =ᵐ[ballMeasure c R] f ∧
      normP c R p H ≤ C * normP c R p f
  chain : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      W2 c R p v H →
    ∀ (B : AreaMat n k → AreaMat n k) (η : ℝ), ContDiff ℝ 1 B →
      (∀ A, ‖fderiv ℝ B A‖ ≤ η) →
      MemLp (B ∘ v.grad) p (ballMeasure c R) ∧
      MemLp (fun x => chainTensor B (v.grad x) (H x)) p (ballMeasure c R) ∧
      WeakHess c R (B ∘ v.grad) (fun x => chainTensor B (v.grad x) (H x))
  green : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ (P : DomainPoint n → AreaMat n k) (D : DomainPoint n → HessMat n k),
      MemLp P p (ballMeasure c R) → MemLp D p (ballMeasure c R) →
      WeakHess c R P D → ContinuousOn P (Metric.closedBall c R) → normalZero c R P →
      (∫ x, tensorTrace (D x) ∂ballMeasure c R) = 0 ∧
      GreenIdentity c R P (fun x => tensorTrace (D x))
  compact : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ (v : ℕ → SobolevField n k) (H : ℕ → DomainPoint n → HessMat n k) (K : ℝ),
      (∀ j, NeumannState c R p (v j) (H j)) →
      (∀ j, (∫ x, (v j).value x ∂ballMeasure c R) = 0) →
      (∀ j, normP c R p (H j) ≤ K) →
      ∃ (v' : SobolevField n k) (H' : DomainPoint n → HessMat n k) (s : ℕ → ℕ),
        StrictMono s ∧ NeumannState c R p v' H' ∧ normP c R p H' ≤ K ∧
        Tendsto (fun j => normP c R 2 ((v (s j)).grad - v'.grad)) atTop (𝓝 0)
  constant_difference : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ (u v : SobolevField n k), W1 c R 2 u → W1 c R 2 v →
      u.grad =ᵐ[ballMeasure c R] v.grad →
      ∃ a : TargetPoint k, (fun x => v.value x + a) =ᵐ[ballMeasure c R] u.value
  shift_constant : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ (v : SobolevField n k) (H : DomainPoint n → HessMat n k) (a : TargetPoint k),
      NeumannState c R p v H →
      NeumannState c R p ⟨fun x => v.value x + a, v.grad⟩ H
  distribution_unique : ∀ (c : DomainPoint n) (R : ℝ), 0 < R →
    ∀ (f g : DomainPoint n → TargetPoint k),
      MemLp f 2 (ballMeasure c R) → MemLp g 2 (ballMeasure c R) →
      (∀ φ : SobolevField n k, W1 c R 2 φ →
        (∫ x, ⟪f x, φ.value x⟫_ℝ ∂ballMeasure c R) =
        (∫ x, ⟪g x, φ.value x⟫_ℝ ∂ballMeasure c R)) →
      f =ᵐ[ballMeasure c R] g

end DeGiorgiCartesian
