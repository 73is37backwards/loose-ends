module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseSelect
public import problems.moreira_versteegen_sumset_growth.lean.Empirical
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology TopologicalSpace MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]

/-- Ordinary ergodic decomposition: the distribution on probability measures,
its barycenter, and the a.e. ergodicity of its components. -/
structure DecompositionData (T : X → X) (ν : ProbabilityMeasure X) where
  distribution : ProbabilityMeasure (ProbabilityMeasure X)
  barycenter : ∀ U : Set X, MeasurableSet U →
    (ν : Measure X) U = ∫⁻ η : ProbabilityMeasure X, (η : Measure X) U
      ∂(distribution : Measure (ProbabilityMeasure X))
  components_ergodic : ∀ᵐ η : ProbabilityMeasure X
    ∂(distribution : Measure (ProbabilityMeasure X)), Ergodic T (η : Measure X)

/-- Classical external analytic inputs, unquantified in any prescribed growth rate.
These are the standard ergodic decomposition and Birkhoff theorems, and
separability of the continuous real functions of a compact metric space. -/
structure ErgodicInputs (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X] : Prop where
  dense_tests : ∃ tests : ℕ → X →ᵇ ℝ, DenseRange tests
  decompose : ∀ (T : X → X) (ν : ProbabilityMeasure X),
    MeasurePreserving T (ν : Measure X) (ν : Measure X) →
      Nonempty (DecompositionData T ν)
  birkhoff : ∀ (T : ℤ → X → X), (∀ t, Continuous (T t)) →
    (∀ a b x, T (a+b) x = T a (T b x)) → (∀ x, T 0 x = x) →
    ∀ (μ : ProbabilityMeasure X), Ergodic (T 1) (μ : Measure X) →
      ∀ f : X →ᵇ ℝ, ∀ᵐ x ∂(μ : Measure X),
        Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => f (T t x)))
          atTop (𝓝 (∫ y, f y ∂μ))

universe u

/-- Uniform availability of the same classical theorems on all compact metrizable
systems in the chosen universe. -/
def UniversalErgodicInputs : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X], ErgodicInputs X

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] in
/-- Measure evaluation is measurable for the probability-measure measurable space. -/
theorem probability_measure_eval_measurable (U : Set X) (hU : MeasurableSet U) :
    Measurable (fun η : ProbabilityMeasure X => (η : Measure X) U) :=
  (Measure.measurable_coe hU).comp measurable_subtype_coe

/-- The support of the decomposition contains almost every component. -/
theorem DecompositionData.ae_support {T : X → X} {ν : ProbabilityMeasure X}
    (d : DecompositionData T ν) :
    ∀ᵐ η : ProbabilityMeasure X ∂(d.distribution : Measure (ProbabilityMeasure X)),
      η ∈ (d.distribution : Measure (ProbabilityMeasure X)).support := by
  exact Measure.support_mem_ae

/-- Countably many Birkhoff tests are valid simultaneously on almost every component. -/
theorem DecompositionData.ae_birkhoff {T : ℤ → X → X} {ν : ProbabilityMeasure X}
    (d : DecompositionData (T 1) ν) (inputs : ErgodicInputs X)
    (hT : ∀ t, Continuous (T t)) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hzero : ∀ x, T 0 x = x) (tests : ℕ → X →ᵇ ℝ) :
    ∀ᵐ η : ProbabilityMeasure X ∂(d.distribution : Measure (ProbabilityMeasure X)),
      ∀ᵐ x ∂(η : Measure X), ∀ j,
        Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t x)))
          atTop (𝓝 (∫ y, tests j y ∂η)) := by
  filter_upwards [d.components_ergodic] with η hη
  rw [ae_all_iff]
  intro j
  exact inputs.birkhoff T hT hadd hzero η hη (tests j)

end MoreiraVersteegenGrowth
