module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseGeneric
public import problems.moreira_versteegen_sumset_growth.lean.RichSelection
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace MoreiraVersteegenGrowth
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
open Finset Filter Topology MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [NormalSpace X]

/-- Open-set consequence of weak genericity, proved here by a continuous bump test. -/
theorem generic_open_positive_fraction
    {T : ℤ → X → X} {w : X} {F : ℕ → Finset ℤ} {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hgen : Generic T w F μ) (hF : ∀ n, (F n).Nonempty)
    {U : Set X} (hU : IsOpen U) (hpos : 0 < μ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * (F n).card ≤ ((F n).filter fun t => T t w ∈ U).card := by
  classical
  have hex : ∃ x ∈ U, x ∈ μ.support := by
    by_contra! h
    have hsub : U ⊆ μ.supportᶜ := fun x hx => h x hx
    have hn := measure_mono (μ := μ) hsub
    rw [Measure.measure_compl_support] at hn
    exact (not_lt_of_ge hn) hpos
  obtain ⟨x,hxU,hxs⟩ := hex
  have hdis : Disjoint Uᶜ ({x} : Set X) := by
    rw [Set.disjoint_singleton_right]
    simpa using hxU
  obtain ⟨g,hg0,hg1,hgr⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton hdis
  let f : X →ᵇ ℝ := ⟨g, ⟨1, fun p q => by
    rw [Real.dist_eq]
    change |g p - g q| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hgr p).1,(hgr q).2],
      by linarith [(hgr p).2,(hgr q).1]⟩⟩⟩
  have hf1 : f x = 1 := hg1 (Set.mem_singleton x)
  have hopen : IsOpen (Function.support (f : X → ℝ)) :=
    isOpen_ne_fun f.continuous continuous_const
  have hxpos : x ∈ Function.support (f : X → ℝ) := by simp [hf1]
  have hms : 0 < μ (Function.support (f : X → ℝ)) :=
    (Measure.mem_support_iff_forall x).mp hxs _ (hopen.mem_nhds hxpos)
  have hi : 0 < ∫ y, f y ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun y => (hgr y).1) (f.integrable (μ := μ))).2 hms
  let c := (∫ y, f y ∂μ)/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hci : c < ∫ y, f y ∂μ := by dsimp [c]; linarith
  refine ⟨c,hc,?_⟩
  have hlim := hgen f
  filter_upwards [hlim.eventually (lt_mem_nhds hci)] with n hn
  have hcard : (0 : ℝ) < (F n).card := by exact_mod_cast (hF n).card_pos
  have hsum : (∑t ∈ F n, f (T t w)) ≤
      (((F n).filter fun t => T t w ∈ U).card : ℝ) := by
    calc
      _ ≤ ∑ t ∈ F n, if T t w ∈ U then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases h : T t w ∈ U
        · rw [ite_eq_left h]
          change g (T t w) ≤ 1
          exact (hgr (T t w)).2
        · have hz : f (T t w) = 0 := hg0 h
          simp [h,hz]
      _ = _ := by simp
  exact ((lt_div_iff₀ hcard).mp hn).le.trans hsum

/-- Finite test neighborhood of a probability measure in the weak topology. -/
def testNeighbourhood (tests : ℕ → X →ᵇ ℝ) (μ : ProbabilityMeasure X)
    (r : ℕ) (ε : ℝ) : Set (ProbabilityMeasure X) :=
  {ν | ∀ j : Fin r, |(∫ x, tests j x ∂ν) - (∫ x, tests j x ∂μ)| < ε}

theorem isOpen_testNeighbourhood (tests : ℕ → X →ᵇ ℝ) (μ : ProbabilityMeasure X)
    (r : ℕ) (ε : ℝ) : IsOpen (testNeighbourhood tests μ r ε) := by
  rw [show testNeighbourhood tests μ r ε =
    ⋂ j : Fin r, {ν : ProbabilityMeasure X |
      |(∫ x, tests j x ∂ν) - (∫ x, tests j x ∂μ)| < ε} by ext ν; simp [testNeighbourhood]]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (tests j)).sub continuous_const).abs continuous_const

/-- Open set of starting points with the first r test averages close to the target. -/
def goodOpen (T : ℤ → X → X) (tests : ℕ → X →ᵇ ℝ)
    (μ : ProbabilityMeasure X) (r L : ℕ) (ε : ℝ) : Set X :=
  {x | ∀ j : Fin r, |prefixAverage (block L 0) (fun t => tests j (T t x)) -
      (∫ y, tests j y ∂μ)| < ε}

theorem isOpen_goodOpen (T : ℤ → X → X) (hT : ∀ t, Continuous (T t))
    (tests : ℕ → X →ᵇ ℝ) (μ : ProbabilityMeasure X) (r L : ℕ) (ε : ℝ) :
    IsOpen (goodOpen T tests μ r L ε) := by
  rw [show goodOpen T tests μ r L ε = ⋂ j : Fin r,
    {x : X | |prefixAverage (block L 0) (fun t => tests j (T t x)) -
      (∫ y, tests j y ∂μ)| < ε} by ext x; simp [goodOpen]]
  apply isOpen_iInter_of_finite
  intro j
  have h : Continuous (fun x => prefixAverage (block L 0) (fun t => tests j (T t x))) := by
    unfold prefixAverage
    exact (continuous_finsetSum _ (fun t _ => (tests j).continuous.comp (hT t))).div_const _
  exact isOpen_lt (h.sub continuous_const).abs continuous_const

/-- Birkhoff convergence on the components and the decomposition barycenter
give a positive-measure good-window set at some fixed arbitrarily large length.
No quantitative generic selection is assumed. -/
theorem exists_positive_goodOpen (T : ℤ → X → X) (hT : ∀ t, Continuous (T t))
    (ν μ : ProbabilityMeasure X) [MeasurableSpace (ProbabilityMeasure X)]
    (D : Measure (ProbabilityMeasure X))
    (tests : ℕ → X →ᵇ ℝ)
    (hs : μ ∈ D.support)
    (hBary : ∀ U : Set X, IsOpen U →
      (ν : Measure X) U = ∫⁻ η : ProbabilityMeasure X, (η : Measure X) U ∂D)
    (hEval : ∀ U : Set X, IsOpen U → Measurable (fun η : ProbabilityMeasure X => (η : Measure X) U))
    (hBirk : ∀ᵐ η : ProbabilityMeasure X ∂D, ∀ᵐ x ∂(η : Measure X), ∀ j,
      Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t x)))
        atTop (𝓝 (∫ y, tests j y ∂η)))
    (r R : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ L ≥ R, 0 < (ν : Measure X) (goodOpen T tests μ r L ε) := by
  classical
  let V := testNeighbourhood tests μ r (ε/2)
  have hV : IsOpen V := isOpen_testNeighbourhood _ _ _ _
  have hμV : μ ∈ V := by
    change ∀ j : Fin r, _ < _
    intro j
    simp [he]
  have hDV : 0 < D V := (Measure.mem_support_iff_forall μ).mp hs _ (hV.mem_nhds hμV)
  by_contra! h
  have hzero : ∀ L ≥ R, ∀ᵐ η : ProbabilityMeasure X ∂D,
      (η : Measure X) (goodOpen T tests μ r L ε) = 0 := by
    intro L hL
    have ho := isOpen_goodOpen T hT tests μ r L ε
    have hz : (ν : Measure X) (goodOpen T tests μ r L ε) = 0 :=
      nonpos_iff_eq_zero.mp (h L hL)
    rw [hBary _ ho] at hz
    exact (lintegral_eq_zero_iff (hEval _ ho)).mp hz
  have hall : ∀ᵐ η : ProbabilityMeasure X ∂D, ∀ n : ℕ, (η : Measure X) (goodOpen T tests μ r (R+n) ε) = 0 := by
    rw [ae_all_iff]
    intro n
    exact hzero _ (by omega)
  have hnotV : ∀ᵐ η : ProbabilityMeasure X ∂D, η ∉ V := by
    filter_upwards [hall,hBirk] with η hη hηB hηV
    have hnull : (η : Measure X) (⋃ n : ℕ, goodOpen T tests μ r (R+n) ε) = 0 :=
      measure_iUnion_null hη
    have hx : ∀ᵐ x ∂(η : Measure X), x ∈ ⋃ n : ℕ, goodOpen T tests μ r (R+n) ε := by
      filter_upwards [hηB] with x hxb
      have hev : ∀ᶠ L : ℕ in atTop, ∀ j : Fin r,
          |prefixAverage (block L 0) (fun t => tests j (T t x)) -
            (∫ y, tests j y ∂η)| < ε/2 := by
        rw [eventually_all]
        intro j
        have hj := hxb j
        rw [Metric.tendsto_nhds] at hj
        simpa [Real.dist_eq] using hj (ε/2) (by positivity)
      obtain ⟨N,hN⟩ := eventually_atTop.1 hev
      refine Set.mem_iUnion.mpr ⟨N,?_⟩
      intro j
      have h1 := hN (R+N) (by omega) j
      have h2 := hηV j
      calc
        |prefixAverage (block (R+N) 0) (fun t => tests j (T t x)) -
            (∫ y, tests j y ∂μ)| ≤
            |prefixAverage (block (R+N) 0) (fun t => tests j (T t x)) -
              (∫ y, tests j y ∂η)| +
            |(∫ y, tests j y ∂η) - (∫ y, tests j y ∂μ)| := by
              have heq : (prefixAverage (block (R+N) 0) (fun t => tests j (T t x)) -
                (∫ y, tests j y ∂μ)) =
                (prefixAverage (block (R+N) 0) (fun t => tests j (T t x)) -
                (∫ y, tests j y ∂η)) + ((∫ y, tests j y ∂η) - (∫ y, tests j y ∂μ)) := by ring
              rw [heq]
              exact abs_add_le _ _
        _ < ε := by linarith
    have hn : ∀ᵐ x ∂(η : Measure X), x ∉ ⋃ n : ℕ, goodOpen T tests μ r (R+n) ε := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
    have hb : ∀ᵐ x ∂(η : Measure X), False := by
      filter_upwards [hx,hn] with x h1 h2
      exact h2 h1
    exact hb.exists.elim fun _ e => e
  have hz : D V = 0 := by simpa [ae_iff] using hnotV
  exact (ne_of_gt hDV) hz

end MoreiraVersteegenGrowth
