module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseSelect
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [HasOuterApproxClosed X]

/-- Weak genericity has a unique finite-measure limit. -/
theorem generic_unique {T : ℤ → X → X} {w : X} {F : ℕ → Finset ℤ}
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Generic T w F μ) (hν : Generic T w F ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique (hμ f) (hν f)

/-- Dense continuous function tests determine the probability measure. -/
theorem probability_eq_of_dense_tests {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (tests : ℕ → X →ᵇ ℝ) (hdense : DenseRange tests)
    (heq : ∀ j, (∫ x, tests j x ∂μ) = ∫ x, tests j x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hn
  have hp : 0 < |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| :=
    abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨j,hj⟩ := hdense.exists_dist_lt f (show 0 < |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| / 3 by positivity)
  have h1 := abs_integral_sub_le_dist μ f (tests j)
  have h2 := abs_integral_sub_le_dist ν (tests j) f
  have he : (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
      ((∫ x, f x ∂μ) - (∫ x, tests j x ∂μ)) +
      ((∫ x, tests j x ∂ν) - (∫ x, f x ∂ν)) := by rw [heq j]; ring
  have hab := abs_add_le ((∫ x, f x ∂μ) - (∫ x, tests j x ∂μ))
    ((∫ x, tests j x ∂ν) - (∫ x, f x ∂ν))
  rw [← he] at hab
  rw [dist_comm f (tests j)] at h1
  have hj' : dist (tests j) f < |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| / 3 := by
    simpa [dist_comm] using hj
  linarith

/-- An ergodic marginal remains fixed in almost every component of a decomposition.
The pointwise Birkhoff theorem on the marginal and on the components is explicit.
The proof uses the barycenter identity on the common null exceptional set, then
uniqueness of the dense continuous integrals. -/
theorem component_projection_fixed
    {T : ℤ → X → X} {S : ℤ → Y → Y}
    (hT : ∀ t, Continuous (T t))
    (p : Y → X) (hp : Continuous p) (hcomm : ∀ t y, p (S t y) = T t (p y))
    (muBase : ProbabilityMeasure X) (ρ : ProbabilityMeasure Y)
    (hproj : (ρ : Measure Y).map p = (muBase : Measure X))
    [MeasurableSpace (ProbabilityMeasure Y)] (D : Measure (ProbabilityMeasure Y))
    (tests : ℕ → X →ᵇ ℝ) (hdense : DenseRange tests)
    (hBary : ∀ U : Set Y, MeasurableSet U →
      (ρ : Measure Y) U = ∫⁻ η : ProbabilityMeasure Y, (η : Measure Y) U ∂D)
    (hEval : ∀ U : Set Y, MeasurableSet U → Measurable (fun η : ProbabilityMeasure Y => (η : Measure Y) U))
    (hBase : ∀ᵐ x ∂(muBase : Measure X), ∀ j,
      Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t x)))
        atTop (𝓝 (∫ x, tests j x ∂muBase)))
    (hComp : ∀ᵐ η : ProbabilityMeasure Y ∂D, ∀ᵐ y ∂(η : Measure Y), ∀ j,
      Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (p (S t y))))
        atTop (𝓝 (∫ y, tests j (p y) ∂η))) :
    ∀ᵐ η : ProbabilityMeasure Y ∂D, (η : Measure Y).map p = (muBase : Measure X) := by
  classical
  let A : Set Y := {y | ∀ j, Tendsto
    (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t (p y))))
      atTop (𝓝 (∫ x, tests j x ∂muBase))}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ j : ℕ, {y : Y | Tendsto
      (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t (p y))))
        atTop (𝓝 (∫ x, tests j x ∂muBase))} by ext y; simp [A]]
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_tendsto
    intro L
    unfold prefixAverage
    exact (continuous_finsetSum _ (fun t _ => (tests j).continuous.comp ((hT t).comp hp))).div_const _ |>.measurable
  have hBase' : ∀ᵐ x ∂(Measure.map p (ρ : Measure Y)), ∀ j,
      Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t x)))
        atTop (𝓝 (∫ x, tests j x ∂muBase)) := by rw [hproj]; exact hBase
  have hAe : ∀ᵐ y ∂(ρ : Measure Y), y ∈ A :=
    ae_of_ae_map hp.measurable.aemeasurable hBase'
  have hAz : (ρ : Measure Y) Aᶜ = 0 := by
    change (ρ : Measure Y) {y | y ∉ A} = 0
    exact ae_iff.mp hAe
  rw [hBary _ hA.compl] at hAz
  have hAzD := (lintegral_eq_zero_iff (hEval _ hA.compl)).mp hAz
  filter_upwards [hAzD,hComp] with η hη hηC
  have ha : ∀ᵐ y ∂(η : Measure Y), y ∈ A := by
    rw [ae_iff]
    change η.toMeasure Aᶜ = 0
    exact hη
  have he : ∀ j, (∫ x, tests j x ∂(Measure.map p (η : Measure Y))) =
      ∫ x, tests j x ∂muBase := by
    intro j
    rw [integral_map hp.measurable.aemeasurable (tests j).continuous.aestronglyMeasurable]
    obtain ⟨y,hyA,hyC⟩ := (ha.and hηC).exists
    have h₁ := hyC j
    simpa only [hcomm] using tendsto_nhds_unique (by simpa only [hcomm] using h₁) (hyA j)
  have : IsProbabilityMeasure (Measure.map p (η : Measure Y)) :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 inferInstance
  exact probability_eq_of_dense_tests tests hdense he

end MoreiraVersteegenGrowth
