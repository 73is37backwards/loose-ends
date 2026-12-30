module

public import problems.degiorgi_cartesian_area.lean.VariationalLimit
public import problems.degiorgi_cartesian_area.lean.VariationalEuler
public import problems.degiorgi_cartesian_area.lean.NeumannPicardStrong

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1500000

theorem normP_le_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {c : DomainPoint n} {R C : ℝ} {p : ℝ≥0∞} (hC : 0 ≤ C) {f : DomainPoint n → E}
    (hm : AEStronglyMeasurable f (ballMeasure c R))
    (hb : ∀ᵐ x ∂ballMeasure c R, ‖f x‖ ≤ C) :
    normP c R p f ≤ C * normP c R p (fun _ : DomainPoint n => (1 : ℝ)) := by
  exact lpNorm_le_mul hC hm (memLp_const (1 : ℝ)) (by simpa using hb)

theorem classicalCost_eq_fieldCost {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    (g : DomainPoint n → TargetPoint k) {u : SobolevField n k}
    (hactual : ∀ x ∈ domainBall c R, u.grad x = derivativeMat u.value x) :
    cartesianCost c R g u.value =
      ∫⁻ x, ENNReal.ofReal (originalDensity g u x) ∂ballMeasure c R := by
  apply lintegral_congr_ae
  filter_upwards [ae_mem_ball c R] with x hx
  simp [originalDensity, hactual x hx]

/-- A regularized solution with a small actual gradient is an approximate
global minimizer of the ORIGINAL functional among ALL C¹ competitors.
Competitors of infinite original energy are included explicitly. -/
theorem calibrated_regular_compare {n k : ℕ} (hIBP : ClassicalIBPInput n k)
    (hDensity : SobolevDensityInput n k)
    {c : DomainPoint n} {R ε σ b : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hA : Continuous (@cartesianArea n k))
    (DF : AreaMat n k → AreaMat n k) (hDF : Continuous DF)
    (hSupport : ∀ P : AreaMat n k, ‖P‖ ≤ b → ∀ Q : AreaMat n k,
      cartesianArea P + ⟪DF P, Q - P⟫_ℝ ≤ cartesianArea Q)
    {g : DomainPoint n → TargetPoint k} (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ)
    {u : SobolevField n k} (hu : W1 c R 2 u)
    (hub : ∀ᵐ x ∂ballMeasure c R, ‖u.value x‖ ≤ σ)
    (hgrad : ∀ᵐ x ∂ballMeasure c R, ‖u.grad x‖ ≤ b)
    (hactual : ∀ x ∈ domainBall c R, u.grad x = derivativeMat u.value x)
    (hEuler : WeakEuler c R DF u (fun x => fidelityGradient ε (u.value x) (g x))) :
    cartesianCost c R g u.value < ⊤ ∧
    ∀ v, ContDiffOn ℝ 1 v (domainBall c R) → cartesianCost c R g u.value ≤
      cartesianCost c R g v + ENNReal.ofReal ε * ballMeasure c R Set.univ := by
  have hu1 : W1 c R 1 u := ⟨hu.1.mono_exponent (by norm_num),
    hu.2.1.mono_exponent (by norm_num), hu.2.2⟩
  have Iu := originalDensity_integrable_of_bounded hA hg hu1 hgb hub hgrad
  have hu_eq := classicalCost_eq_fieldCost g hactual
  refine ⟨?_,?_⟩
  · rw [hu_eq]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (originalDensity_nonneg g u))).1 Iu.2
  intro v hv
  by_cases hfin : cartesianCost c R g v < ⊤
  · have hv1 := finite_classical_W1 hIBP hR hg hgb hv hfin
    have Iv := originalDensity_integrable_of_finite hA hg hv1 hfin
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : AreaMat n k) b).exists_bound_of_continuousOn hDF.continuousOn
    let C' := max C 0
    have hC' : 0 ≤ C' := le_max_right _ _
    have hb : ∀ᵐ x ∂ballMeasure c R, ‖DF (u.grad x)‖ ≤ C' := by
      filter_upwards [hgrad] with x hx
      exact (hC _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans (le_max_left _ _)
    have hhm := (fidelityGradient_memLp hε hu.1.aestronglyMeasurable hg).aestronglyMeasurable
    have hv_eq : cartesianCost c R g v =
        ∫⁻ x, ENNReal.ofReal (originalDensity g (classicalField v) x) ∂ballMeasure c R := rfl
    rw [hu_eq, hv_eq]
    exact calibrated_original_compare (u := u) (v := classicalField v) (g := g)
      hDensity hR hε hC' DF hDF hSupport hu1 hv1 hgrad hb hhm hEuler Iu Iv
  · rw [not_lt_top_iff.mp hfin, top_add]
    exact le_top

/-- Zero is a genuine finite-energy classical competitor, independent of all
regularized solutions. -/
theorem zero_cartesianCost_finite {n k : ℕ} {c : DomainPoint n} {R σ : ℝ}
    {g : DomainPoint n → TargetPoint k} (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ) :
    cartesianCost c R g (fun _ => (0 : TargetPoint k)) < ⊤ := by
  have hD (x : DomainPoint n) : derivativeMat (fun _ : DomainPoint n => (0 : TargetPoint k)) x = 0 := by
    ext ⟨i,j⟩
    simp [derivativeMat]
  unfold cartesianCost
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_const_lt_top (c := ENNReal.ofReal (1 + σ)) ENNReal.ofReal_ne_top)
  filter_upwards [hgb] with x hx
  apply ENNReal.ofReal_le_ofReal
  rw [hD, cartesianArea_zero, zero_sub, norm_neg]
  exact add_le_add le_rfl hx

/-- Compactness joins the individually calibrated regularized solutions into
an attained minimum with finite original cost. All W²,p bounds here are on a
single fixed ball; they need not be uniform in radius. -/
theorem attainment_from_calibrated_family {n k : ℕ} (hComp : C1CompactnessInput n k)
    {c : DomainPoint n} {R p C σ : ℝ} (hR : 0 < R) (hp : (n : ℝ) < p)
    (hA : Continuous (@cartesianArea n k))
    {g : DomainPoint n → TargetPoint k} (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hgb : ∀ᵐ x ∂ballMeasure c R, ‖g x‖ ≤ σ)
    (u : ℕ → SobolevField n k) (H : ℕ → DomainPoint n → HessMat n k)
    (hstate : ∀ j, NeumannState c R (ENNReal.ofReal p) (u j) (H j))
    (hbound : ∀ j, normP c R (ENNReal.ofReal p) (u j).value ≤ C ∧
      normP c R (ENNReal.ofReal p) (u j).grad ≤ C ∧
      normP c R (ENNReal.ofReal p) (H j) ≤ C)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ j v, ContDiffOn ℝ 1 v (domainBall c R) →
      cartesianCost c R g (u j).value ≤
      cartesianCost c R g v + ENNReal.ofReal (ε j) * ballMeasure c R Set.univ) :
    ∃ v : DomainPoint n → TargetPoint k, ContDiffOn ℝ 1 v (domainBall c R) ∧
      cartesianCost c R g v < ⊤ ∧
      ∀ w, ContDiffOn ℝ 1 w (domainBall c R) → cartesianCost c R g v ≤ cartesianCost c R g w := by
  have hact := fun j => (hstate j).2.2.2.2.1
  obtain ⟨s,v,hs,hv,hconv⟩ := hComp c R p C hR hp u H (fun j => (hstate j).1)
    (fun j => (hstate j).2.2.1) (fun j => (hstate j).2.2.2.1) hact hbound
  have hpt := pointwise_of_uniform_C1 hact hconv
  have hmin := calibrated_limit hA hg (fun j => (u (s j)).value) v
    (fun j => (hstate (s j)).2.2.1.mono Metric.ball_subset_closedBall)
    hpt (ε ∘ s) (hε.comp hs.tendsto_atTop)
    (fun j => happrox (s j))
  refine ⟨v,hv,?_,hmin⟩
  exact (hmin (fun _ => (0 : TargetPoint k)) contDiffOn_const).trans_lt (zero_cartesianCost_finite hgb)

end DeGiorgiCartesian
