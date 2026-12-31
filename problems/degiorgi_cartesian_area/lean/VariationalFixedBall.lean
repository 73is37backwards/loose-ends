module

public import problems.degiorgi_cartesian_area.lean.VariationalAssembly
public import problems.degiorgi_cartesian_area.lean.VariationalPDE
public import problems.degiorgi_cartesian_area.lean.VariationalCompactness
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-- Fixed-ball assembly of the direct method, nonlinear Neumann regularity,
uniform gradient estimate, global tangent calibration and compactness.
The gradient-bootstrapping implication is an intermediate proof lemma here:
it is discharged by the radius-independent analytic estimate at the headline. -/
theorem fixed_ball_attainment {n k : ℕ} (hCompact : SobolevWeakCompactnessInput n k)
    (hChain : ClipChainInput n k) (hIBP : ClassicalIBPInput n k)
    (hDensity : SobolevDensityInput n k) (hComp : C1CompactnessInput n k)
    {p C : ℝ} (hp : (n : ℝ) < p)
    (I : NeumannInputs n k (ENNReal.ofReal p) C) (hC : 0 ≤ C)
    {c : DomainPoint n} {R σ b : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hb : 0 < b)
    (hA : Continuous (@cartesianArea n k))
    (F : AreaMat n k → ℝ) (η : NNReal) (hF : ContDiff ℝ 2 F)
    (hInv : AreaInvariant F) (hConv : ConvexOn ℝ Set.univ F)
    (hF0 : ∃ m > 0, ∀ P, 0 ≤ F P ∧ m * ‖P‖^2 ≤ F P)
    (hPert : LipschitzWith η (fun A => gradient F A-A))
    (hη : (η : ℝ) < 1) (hCe : C * ((n:ℝ)*η) ≤ 1/2)
    (hSupport : ∀ P : AreaMat n k, ‖P‖ ≤ b → ∀ Q : AreaMat n k,
      cartesianArea P + ⟪gradient F P, Q - P⟫_ℝ ≤ cartesianArea Q)
    (hBoot : ∀ (u : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R (ENNReal.ofReal p) u H →
      (∀ x ∈ Metric.closedBall c R, ‖u.value x‖ ≤ σ) →
      (∀ᵐ x ∂ballMeasure c R, ‖tensorTrace (H x)‖ ≤ 1 + ((n:ℝ)*η)*‖H x‖) →
      ∀ x ∈ Metric.closedBall c R, ‖u.grad x‖ ≤ b)
    {g : DomainPoint n → TargetPoint k} (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) :
    ∃ v : DomainPoint n → TargetPoint k, ContDiffOn ℝ 1 v (domainBall c R) ∧
      cartesianCost c R g v < ⊤ ∧
      ∀ w, ContDiffOn ℝ 1 w (domainBall c R) → cartesianCost c R g v ≤ cartesianCost c R g w := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : ∀ A, HasFDerivAt F (innerSL ℝ (gradient F A)) A :=
    fun A => ((hF.differentiable (by norm_num)) A).hasGradientAt.hasFDerivAt
  have hFn : ∀ A, 0 ≤ F A := by
    obtain ⟨m,hm,h⟩ := hF0
    exact fun A => (h A).1
  let L := normP c R (ENNReal.ofReal p) (fun _ : DomainPoint n => (1 : ℝ))
  let M := max (σ*L) (max (b*L) (2*C*L))
  have each (j : ℕ) : ∃ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R (ENNReal.ofReal p) v H ∧
      (normP c R (ENNReal.ofReal p) v.value ≤ M ∧
        normP c R (ENNReal.ofReal p) v.grad ≤ M ∧
        normP c R (ENNReal.ofReal p) H ≤ M) ∧
      ∀ w, ContDiffOn ℝ 1 w (domainBall c R) → cartesianCost c R g v.value ≤
        cartesianCost c R g w + ENNReal.ofReal (ε j) * ballMeasure c R Set.univ := by
    obtain ⟨u,hu,_,hub,hmin⟩ := clipped_minimizer_from_compactness hCompact hChain hR (he j) hσ
      hInv hConv hF0 (by positivity : 0 ≤ 1+(η : ℝ)) (gradient_surrogate_continuous hF)
      hD (gradient_surrogate_lip hPert) hg hgb
    obtain ⟨v,H,hv,hH,hE,hStrong,hvB⟩ := regularized_state_of_min hIBP I hC hR (he j) F η
      hF hInv hFn hPert hη hCe hg hgb u hu hub hmin
    have hgB := hBoot v H hv hvB hStrong
    have hvAE : ∀ᵐ x ∂ballMeasure c R, ‖v.value x‖ ≤ σ :=
      (ae_mem_ball c R).mono fun x hx => hvB x (Metric.ball_subset_closedBall hx)
    have hgAE : ∀ᵐ x ∂ballMeasure c R, ‖v.grad x‖ ≤ b :=
      (ae_mem_ball c R).mono fun x hx => hgB x (Metric.ball_subset_closedBall hx)
    have hvU := normP_le_bound (p := ENNReal.ofReal p) hσ.le hv.1.1.1.aestronglyMeasurable hvAE
    have hgU := normP_le_bound (p := ENNReal.ofReal p) hb.le hv.1.1.2.1.aestronglyMeasurable hgAE
    have hcomp := calibrated_regular_compare hIBP hDensity hR (he j) hA (gradient F)
      (gradient_surrogate_continuous hF) hSupport hg hgb hv.2.1 hvAE hgAE hv.2.2.2.2.1 hE
    refine ⟨v,H,hv,⟨hvU.trans (le_max_left _ _), hgU.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hH.trans ((le_max_right _ _).trans (le_max_right _ _))⟩,hcomp.2⟩
  choose v H hv using each
  exact attainment_from_calibrated_family hComp hR hp hA hg hgb v H (fun j => (hv j).1)
    (fun j => (hv j).2.1) ε he0 (fun j => (hv j).2.2)

end DeGiorgiCartesian
