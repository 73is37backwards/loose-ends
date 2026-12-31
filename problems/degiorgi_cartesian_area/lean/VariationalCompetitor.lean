module

public import problems.degiorgi_cartesian_area.lean.VariationalSobolev
public import problems.degiorgi_cartesian_area.lean.AreaSupportMatrix
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- An ordinary C¹ competitor and its actual derivative representatives. -/
noncomputable def classicalField {n k : ℕ} (u : DomainPoint n → TargetPoint k) : SobolevField n k :=
  ⟨u, derivativeMat u⟩

theorem derivativeMat_continuousOn {n k : ℕ} {u : DomainPoint n → TargetPoint k}
    {s : Set (DomainPoint n)} (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) :
    ContinuousOn (derivativeMat u) s := by
  unfold derivativeMat
  apply (PiLp.continuous_toLp 2 (fun _ : Fin k × Fin n => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro p
  apply (PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) p.1).comp_continuousOn
  exact (hu.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const

/-- Ordinary local integration by parts for C¹ functions and smooth compactly supported tests.
No boundary condition on the function is asserted or used. -/
def ClassicalIBPInput (n k : ℕ) : Prop :=
  ∀ c R (u : DomainPoint n → TargetPoint k), 0 < R →
    ContDiffOn ℝ 1 u (domainBall c R) → WeakGrad c R u (derivativeMat u)

/-- The original area controls the gradient norm, even at unbounded gradients. -/
theorem norm_le_cartesianArea {n k : ℕ} (P : AreaMat n k) : ‖P‖ ≤ cartesianArea P := by
  apply le_trans _ (cartesianArea_lower P)
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)

theorem datum_memLp {n k : ℕ} {c : DomainPoint n} {R σ : ℝ}
    {g : DomainPoint n → TargetPoint k} (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) (p : ℝ≥0∞) :
    MemLp g p (ballMeasure c R) :=
  MemLp.of_bound hg σ hb

/-- Finite original area plus fidelity forces both the competitor and its derivative
into L¹. No stronger Sobolev membership of a competitor is presumed. -/
theorem finite_classical_W1 {n k : ℕ} (hIBP : ClassicalIBPInput n k)
    {c : DomainPoint n} {R σ : ℝ} (hR : 0 < R) {g v : DomainPoint n → TargetPoint k}
    (hg : AEStronglyMeasurable g (ballMeasure c R)) (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ)
    (hv : ContDiffOn ℝ 1 v (domainBall c R)) (hfin : cartesianCost c R g v < ⊤) :
    W1 c R 1 (classicalField v) := by
  have hmeas : AEStronglyMeasurable v (ballMeasure c R) :=
    hv.continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hdmeas : AEStronglyMeasurable (derivativeMat v) (ballMeasure c R) :=
    (derivativeMat_continuousOn Metric.isOpen_ball hv).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hd : Integrable (derivativeMat v) (ballMeasure c R) := by
    refine ⟨hdmeas, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hfin
    exact (norm_le_cartesianArea _).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hdif : Integrable (fun x => v x - g x) (ballMeasure c R) := by
    refine ⟨hmeas.sub hg, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hfin
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hval : Integrable v (ballMeasure c R) := by
    have h := hdif.add ((datum_memLp hg hgb 1).integrable le_rfl)
    exact h.congr (Filter.Eventually.of_forall fun x => by change v x - g x + g x = v x; abel)
  exact ⟨(memLp_one_iff_integrable).2 hval, (memLp_one_iff_integrable).2 hd,
    hIBP c R v hR hv⟩

end DeGiorgiCartesian
