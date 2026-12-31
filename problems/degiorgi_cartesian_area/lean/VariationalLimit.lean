module

public import problems.degiorgi_cartesian_area.lean.VariationalTangent
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

/-- Ordinary compact embedding W²,p ↪ C¹ on a fixed ball for p>n,
stated on the chosen continuous representatives with their actual interior
derivatives. Uniform W²,p bounds and C¹ closure regularity are hypotheses. -/
def C1CompactnessInput (n k : ℕ) : Prop :=
  ∀ c R (p C : ℝ), 0 < R → (n : ℝ) < p →
    ∀ (u : ℕ → SobolevField n k) (H : ℕ → DomainPoint n → HessMat n k),
      (∀ j, W2 c R (ENNReal.ofReal p) (u j) (H j)) →
      (∀ j, ContDiffOn ℝ 1 (u j).value (Metric.closedBall c R)) →
      (∀ j, ContinuousOn (u j).grad (Metric.closedBall c R)) →
      (∀ j x, x ∈ domainBall c R → (u j).grad x = derivativeMat (u j).value x) →
      (∀ j, normP c R (ENNReal.ofReal p) (u j).value ≤ C ∧
        normP c R (ENNReal.ofReal p) (u j).grad ≤ C ∧
        normP c R (ENNReal.ofReal p) (H j) ≤ C) →
      ∃ (s : ℕ → ℕ) (v : DomainPoint n → TargetPoint k), StrictMono s ∧
        ContDiffOn ℝ 1 v (domainBall c R) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ x ∈ domainBall c R,
          ‖(u (s j)).value x - v x‖ < δ ∧
          ‖(u (s j)).grad x - derivativeMat v x‖ < δ

theorem classicalDensity_measurable {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    (hA : Continuous (@cartesianArea n k)) {g v : DomainPoint n → TargetPoint k}
    (hg : AEStronglyMeasurable g (ballMeasure c R))
    (hv : ContDiffOn ℝ 1 v (domainBall c R)) :
    AEStronglyMeasurable (originalDensity g (classicalField v)) (ballMeasure c R) := by
  have hvm : AEStronglyMeasurable v (ballMeasure c R) :=
    hv.continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hdm : AEStronglyMeasurable (derivativeMat v) (ballMeasure c R) :=
    (derivativeMat_continuousOn Metric.isOpen_ball hv).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  exact (hA.comp_aestronglyMeasurable hdm).add ((hvm.sub hg).norm)

/-- The regularized comparison passes to the actual original energy by Fatou.
The surface density is used only through continuity, and no global convexity
is used in this limit. -/
theorem calibrated_limit {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    (hA : Continuous (@cartesianArea n k)) {g : DomainPoint n → TargetPoint k}
    (hg : AEStronglyMeasurable g (ballMeasure c R))
    (u : ℕ → DomainPoint n → TargetPoint k) (v : DomainPoint n → TargetPoint k)
    (hu : ∀ j, ContDiffOn ℝ 1 (u j) (domainBall c R))
    (hconv : ∀ x ∈ domainBall c R, Tendsto (fun j => u j x) atTop (𝓝 (v x)) ∧
      Tendsto (fun j => derivativeMat (u j) x) atTop (𝓝 (derivativeMat v x)))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hcomp : ∀ j w, ContDiffOn ℝ 1 w (domainBall c R) →
      cartesianCost c R g (u j) ≤ cartesianCost c R g w +
        ENNReal.ofReal (ε j) * ballMeasure c R Set.univ) :
    ∀ w, ContDiffOn ℝ 1 w (domainBall c R) → cartesianCost c R g v ≤ cartesianCost c R g w := by
  intro w hw
  let f := fun j x => ENNReal.ofReal (originalDensity g (classicalField (u j)) x)
  have hfm : ∀ j, AEMeasurable (f j) (ballMeasure c R) := fun j =>
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      (classicalDensity_measurable hA hg (hu j))).aemeasurable
  have hlim : ∀ᵐ x ∂ballMeasure c R, Filter.liminf (fun j => f j x) atTop =
      ENNReal.ofReal (originalDensity g (classicalField v) x) := by
    filter_upwards [ae_mem_ball c R] with x hx
    obtain ⟨hv,hd⟩ := hconv x hx
    apply Tendsto.liminf_eq
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hA.continuousAt.tendsto.comp hd).add ((hv.sub tendsto_const_nhds).norm))
  have hfatu := lintegral_liminf_le' (u := atTop) hfm
  change (∫⁻ x, Filter.liminf (fun j => f j x) atTop ∂ballMeasure c R) ≤
    Filter.liminf (fun j => cartesianCost c R g (u j)) atTop at hfatu
  rw [lintegral_congr_ae hlim] at hfatu
  change cartesianCost c R g v ≤ Filter.liminf (fun j => cartesianCost c R g (u j)) atTop at hfatu
  have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε
  have he : Tendsto (fun j => ENNReal.ofReal (ε j) * ballMeasure c R Set.univ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top (ballMeasure c R) Set.univ))
  have ht : Tendsto (fun j => cartesianCost c R g w +
      ENNReal.ofReal (ε j) * ballMeasure c R Set.univ) atTop (𝓝 (cartesianCost c R g w)) := by
    simpa using tendsto_const_nhds.add he
  exact hfatu.trans ((Filter.liminf_le_liminf (Filter.Eventually.of_forall fun j => hcomp j w hw)).trans_eq ht.liminf_eq)

/-- Compactness-selected uniform C¹ convergence implies the pointwise convergence
actually used by Fatou's lemma. -/
theorem pointwise_of_uniform_C1 {n k : ℕ} {c : DomainPoint n} {R : ℝ}
    {u : ℕ → SobolevField n k} {s : ℕ → ℕ} {v : DomainPoint n → TargetPoint k}
    (hactual : ∀ j x, x ∈ domainBall c R → (u j).grad x = derivativeMat (u j).value x)
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ x ∈ domainBall c R,
      ‖(u (s j)).value x - v x‖ < δ ∧
      ‖(u (s j)).grad x - derivativeMat v x‖ < δ) :
    ∀ x ∈ domainBall c R,
      Tendsto (fun j => (u (s j)).value x) atTop (𝓝 (v x)) ∧
      Tendsto (fun j => derivativeMat (u (s j)).value x) atTop (𝓝 (derivativeMat v x)) := by
  intro x hx
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hconv δ hδ] with j hj
    simpa [dist_eq_norm] using (hj x hx).1
  · apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hconv δ hδ] with j hj
    simpa [dist_eq_norm, hactual (s j) x hx] using (hj x hx).2

end DeGiorgiCartesian
