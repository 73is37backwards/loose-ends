module

public import problems.degiorgi_cartesian_area.lean.VariationalFixedBall
public import problems.degiorgi_cartesian_area.lean.VariationalParameters
public import problems.degiorgi_cartesian_area.lean.AreaSupportProperties

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

/-- Dimension-dependent exponent fixed before the choice of ball. -/
def proofExponent (n : ℕ) : ℝ := (n : ℝ) + 3

/-- Ordinary variational and Sobolev premises, and the classical linear
Neumann inverse with a radius-independent estimate. The component propositions
state the exact external inputs without any nonlinear area conclusion. -/
structure BaseAnalyticInputs : Prop where
  /-- Kinnunen, *Sobolev Spaces* (Aalto, 2026), §1.1 Remarks 1.3(1):
  the ordinary derivative agrees with the weak derivative. -/
  integrationByParts : ∀ n k : ℕ, 0 < n → 0 < k → ClassicalIBPInput n k
  /-- Kinnunen, Theorem 2.36 (ACL characterization): ordinary chain rule
  along almost every coordinate line, with derivative locality on level sets. -/
  clippingChain : ∀ n k : ℕ, 0 < n → 0 < k → ClipChainInput n k
  /-- Kinnunen, Theorem 2.20: bounded sequences in W¹,² have subsequences
  with weak convergence of both the values and the derivatives. -/
  weakCompactness : ∀ n k : ℕ, 0 < n → 0 < k → SobolevWeakCompactnessInput n k
  /-- Evans, *Partial Differential Equations*, 2nd ed., §5.3.3, Theorem 3:
  smooth-up-to-the-boundary approximation in W¹,¹ on bounded C¹ domains. -/
  density : ∀ n k : ℕ, 0 < n → 0 < k → SobolevDensityInput n k
  /-- Standard compact Sobolev embedding from W²,p to C¹ on a fixed
  smooth bounded domain for finite p>n (Morrey and Arzelà–Ascoli). -/
  compactC1 : ∀ n k : ℕ, 0 < n → 0 < k → C1CompactnessInput n k
  /-- Classical homogeneous linear Neumann Poisson problem, with uniform
  Hessian estimate by dilation; see the sources documented in NeumannInputs. -/
  neumann : ∀ n k : ℕ, 0 < n → 0 < k →
    ∃ C > 0, NeumannInputs n k (ENNReal.ofReal (proofExponent n)) C

/-- Output of the independently proved radius-uniform gradient estimate.
This is ONLY an intermediate interface, instantiated by the analytic bootstrap
theorem in the final literal headline, not an external premise of that headline. -/
def UniformBootstrapProperty (n k : ℕ) (p : ℝ≥0∞) (C : ℝ) : Prop :=
  ∃ K > 0, ∀ (c : DomainPoint n) (R σ e : ℝ)
    (u : SobolevField n k) (H : DomainPoint n → HessMat n k),
    0 < R → 0 < σ → 0 ≤ e → C*e ≤ 1/4 → e ≤ 1 →
    NeumannState c R p u H →
    (∀ x ∈ Metric.closedBall c R, ‖u.value x‖ ≤ σ) →
    (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖ ≤ 1+e*‖H x‖) →
    ∀ x ∈ Metric.closedBall c R, ‖u.grad x‖ ≤ K * Real.sqrt σ

/-- All analytic constants, surrogate, support radius and amplitude threshold
are chosen before the arbitrary ball, bounded datum, and smoothing sequence. -/
theorem cartesian_area_from_bootstrap (A : BaseAnalyticInputs)
    (hU : ∀ n k : ℕ, 0 < n → 0 < k →
      ∃ C > 0, UniformBootstrapProperty n k (ENNReal.ofReal (proofExponent n)) C) :
    CartesianAreaConjecture := by
  intro n k hn hk
  let p := proofExponent n
  have hp : (n : ℝ) < p := by dsimp [p,proofExponent]; linarith
  obtain ⟨C_N,hCN,IN⟩ := A.neumann n k hn hk
  obtain ⟨C_G,hCG,K,hK,hBoot⟩ := hU n k hn hk
  obtain ⟨η,hη0,hη,hNe,hGe,he⟩ := choose_perturbation n hCN.le hCG.le
  obtain ⟨S⟩ := exists_areaSurrogate n k η hη0
  obtain ⟨b,hb,hbS,hSupport⟩ := S.globalSupport hη
  obtain ⟨σ,hσ,hσb⟩ := choose_amplitude hb hK
  have hF0 : ∃ m > 0, ∀ P : AreaMat n k, 0 ≤ S.F P ∧ m * ‖P‖^2 ≤ S.F P := by
    refine ⟨(1-(η:ℝ))/2, by linarith,?_⟩
    intro P
    have hg := (S.growth hη P).1
    constructor
    · nlinarith [sq_nonneg ‖P‖, mul_nonneg (show 0 ≤ (1-(η:ℝ))/2 by linarith) (sq_nonneg ‖P‖)]
    · linarith
  refine ⟨σ,hσ,?_⟩
  intro c R hR g hg hgb
  refine fixed_ball_attainment (A.weakCompactness n k hn hk) (A.clippingChain n k hn hk)
    (A.integrationByParts n k hn hk) (A.density n k hn hk) (A.compactC1 n k hn hk) hp IN hCN.le
    hR hσ hb cartesianArea_smooth.continuous S.F η S.smooth S.invariant (S.convex hη)
    hF0 S.perturb hη hNe hSupport ?_ hg hgb
  intro u H hu hub hStrong x hx
  exact ((hBoot c R σ ((n:ℝ)*η) u H hR hσ (by positivity) hGe he hu hub hStrong x hx)).trans hσb.le

end DeGiorgiCartesian
