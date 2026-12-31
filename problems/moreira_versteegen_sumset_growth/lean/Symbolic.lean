module
public import problems.moreira_versteegen_sumset_growth.lean.InitialDensity
public import problems.moreira_versteegen_sumset_growth.lean.Empirical
public import problems.moreira_versteegen_sumset_growth.lean.PhaseClassical
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Clopen

@[expose] public section

namespace MoreiraVersteegenGrowth
noncomputable section
open Finset Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal BigOperators BoundedContinuousFunction

/-- The two-sided binary symbolic space, with its product topology. -/
abbrev BinaryShift := ℤ → Bool

/-- The shift by an integer t, with the convention that testing coordinate 0
after shifting reads coordinate t of the original point. -/
def symbolicShift (t : ℤ) (x : BinaryShift) : BinaryShift := fun z => x (z+t)

theorem symbolicShift_add (a b : ℤ) (x : BinaryShift) :
    symbolicShift (a+b) x = symbolicShift a (symbolicShift b x) := by
  funext z
  simp [symbolicShift, add_assoc]

theorem symbolicShift_zero (x : BinaryShift) : symbolicShift 0 x = x := by
  funext z
  simp [symbolicShift]

theorem symbolicShift_continuous (t : ℤ) : Continuous (symbolicShift t) :=
  continuous_pi fun z => continuous_apply (z+t)

/-- The clopen cylinder reading a one at coordinate zero. -/
def symbolicEvent : Set BinaryShift := {x | x 0 = true}

theorem symbolicEvent_clopen : IsClopen symbolicEvent := by
  change IsClopen ((fun x : BinaryShift => x 0) ⁻¹' ({true} : Set Bool))
  exact (isClopen_discrete _).preimage (continuous_apply 0)

/-- Extend A by zero outside the positive integers. -/
def symbolicPoint (A : Set ℕ) : BinaryShift := fun z => by
  classical
  exact if z ∈ positiveLift A then true else false

theorem symbolic_shift_hit (A : Set ℕ) (t : ℤ) :
    symbolicShift t (symbolicPoint A) ∈ symbolicEvent ↔ t ∈ positiveLift A := by
  classical
  simp [symbolicShift, symbolicPoint, symbolicEvent]

/-- At time a positive natural number, the symbolic return condition is
literally membership in A. -/
theorem symbolic_nat_hit (A : Set ℕ) {n : ℕ} (hn : 0 < n) :
    symbolicShift (n : ℤ) (symbolicPoint A) ∈ symbolicEvent ↔ n ∈ A := by
  rw [symbolic_shift_hit]
  simp [positiveLift, hn]

/-- The real-valued bounded continuous indicator of the cylinder. -/
def symbolicTest : BinaryShift →ᵇ ℝ := by
  classical
  refine BoundedContinuousFunction.mkOfBound
    ⟨symbolicEvent.indicator 1, symbolicEvent_clopen.continuous_indicator continuous_const⟩ 1 ?_
  intro x y
  by_cases hx : x ∈ symbolicEvent <;> by_cases hy : y ∈ symbolicEvent <;>
    simp [Set.indicator, hx, hy, Real.dist_eq]

theorem symbolicTest_apply (x : BinaryShift) :
    symbolicTest x = symbolicEvent.indicator 1 x := rfl

theorem symbolicTest_integral (μ : Measure BinaryShift) :
    (∫ x, symbolicTest x ∂μ) = μ.real symbolicEvent := by
  simp_rw [symbolicTest_apply]
  exact integral_indicator_one symbolicEvent_clopen.2.measurableSet

/-- The clopen cylinder average at an honest initial prefix is exactly the
source's ordinary density count, not a shifted density. -/
theorem symbolic_prefix_average (A : Set ℕ) (M : ℕ) :
    prefixAverage (block M 1) (fun t => symbolicTest (symbolicShift t (symbolicPoint A))) =
      (intPrefixCount A M : ℝ) / (M : ℝ) := by
  classical
  unfold prefixAverage
  rw [card_block, intPrefixCount]
  simp_rw [symbolicTest_apply, Set.indicator_apply, symbolic_shift_hit, Pi.one_apply]
  rw [Finset.sum_boole]

/-- Construct the initial invariant probability measure and prefix-rich generic
sequence from ordinary positive upper density. No growth-aware correspondence
principle is assumed. -/
theorem symbolic_initial_measure (A : Set ℕ) (H : ℕ → ℕ)
    (hA : 0 < ordinaryUpperDensity A) (hH : Sublinear H) :
    ∃ (μ : ProbabilityMeasure BinaryShift) (F : ℕ → Finset ℤ) (M : ℕ → ℕ),
      RichSequence (fun n => max 1 (H n)) F M ∧
      Generic symbolicShift (symbolicPoint A) F (μ : Measure BinaryShift) ∧
      MeasurePreserving (symbolicShift 1) (μ : Measure BinaryShift) (μ : Measure BinaryShift) ∧
      0 < (μ : Measure BinaryShift) symbolicEvent := by
  obtain ⟨δ, hd, M, hr, hcount⟩ := initial_positive_density_rich A H hA hH
  obtain ⟨μ, σ, hσ, hg, hp⟩ :=
    rich_generic_limit symbolicShift (symbolicPoint A) symbolicShift_continuous symbolicShift_add hr
  refine ⟨μ, (fun n => block (M n) 1) ∘ σ, M ∘ σ, hr.comp hσ, hg, hp, ?_⟩
  have hlim := hg symbolicTest
  have hb (n : ℕ) :
      δ ≤ prefixAverage (((fun n => block (M n) 1) ∘ σ) n)
        (fun t => symbolicTest (symbolicShift t (symbolicPoint A))) := by
    change δ ≤ prefixAverage (block (M (σ n)) 1) _
    rw [symbolic_prefix_average]
    have hcard : 0 < M (σ n) := by
      simpa [card_block] using (hr.nonempty (σ n)).card_pos
    have hc : (0 : ℝ) < M (σ n) := by exact_mod_cast hcard
    rw [le_div_iff₀ hc]
    simpa [card_block] using hcount (σ n)
  have hi := ge_of_tendsto' hlim hb
  rw [symbolicTest_integral] at hi
  exact ENNReal.toReal_pos_iff.mp (hd.trans_le hi) |>.1

/-- A positive-measure open set occurs in some ergodic component in the
topological support of its decomposition law. This choice uses only the
ordinary barycenter identity and full-measure ergodicity. -/
theorem exists_supported_positive_component {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X]
    [SecondCountableTopology (ProbabilityMeasure X)]
    (f : X → X) (ν : ProbabilityMeasure X)
    (D : Measure (ProbabilityMeasure X)) (U : Set X) (hU : IsOpen U)
    (hpos : 0 < (ν : Measure X) U)
    (hBary : ∀ V : Set X, IsOpen V →
      (ν : Measure X) V = ∫⁻ η : ProbabilityMeasure X, (η : Measure X) V ∂D)
    (hErg : ∀ᵐ η : ProbabilityMeasure X ∂D, Ergodic f (η : Measure X)) :
    ∃ μ : ProbabilityMeasure X, μ ∈ D.support ∧
      Ergodic f (μ : Measure X) ∧ 0 < (μ : Measure X) U := by
  by_contra! h
  have hz : (fun η : ProbabilityMeasure X => (η : Measure X) U) =ᵐ[D] (fun _ => 0) := by
    filter_upwards [D.support_mem_ae, hErg] with x hs he
    exact le_antisymm (h x hs he) bot_le
  rw [hBary U hU, lintegral_congr_ae hz, lintegral_zero] at hpos
  exact (lt_irrefl 0) hpos

/-- The initial zero-dimensional rich cube datum, using only the ordinary
ergodic decomposition and Birkhoff inputs. The quantitative subsequence
selection is supplied by the proved rich-window packing theorem. -/
theorem symbolic_initial_ergodic (inputs : ErgodicInputs BinaryShift)
    (A : Set ℕ) (H : ℕ → ℕ) (hA : 0 < ordinaryUpperDensity A)
    (hH : Sublinear H) :
    ∃ (μ : ProbabilityMeasure BinaryShift) (F : ℕ → Finset ℤ) (M : ℕ → ℕ),
      RichSequence (fun n => max 1 (H n)) F M ∧
      Generic symbolicShift (symbolicPoint A) F (μ : Measure BinaryShift) ∧
      Ergodic (symbolicShift 1) (μ : Measure BinaryShift) ∧
      0 < (μ : Measure BinaryShift) symbolicEvent := by
  obtain ⟨ν,F,M,hr,hg,hInv,hpos⟩ := symbolic_initial_measure A H hA hH
  obtain ⟨d⟩ := inputs.decompose (symbolicShift 1) ν hInv
  have hBary (U : Set BinaryShift) (hu : IsOpen U) :=
    d.barycenter U hu.measurableSet
  have hEval (U : Set BinaryShift) (hu : IsOpen U) :=
    probability_measure_eval_measurable U hu.measurableSet
  obtain ⟨μ, hsup, hErg, hμpos⟩ := exists_supported_positive_component (symbolicShift 1) ν
    (d.distribution : Measure (ProbabilityMeasure BinaryShift)) symbolicEvent
    symbolicEvent_clopen.2 hpos hBary d.components_ergodic
  obtain ⟨tests, hdense⟩ := inputs.dense_tests
  have hBirk := d.ae_birkhoff inputs symbolicShift_continuous symbolicShift_add
    symbolicShift_zero tests
  have hh : ∀ n : ℕ, 0 < max 1 (H n) := fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨σ,G,hσ,hsub,hG,hgen⟩ :=
    select_supported_component symbolicShift_continuous symbolicShift_add hh hr ν μ hg
      (d.distribution : Measure (ProbabilityMeasure BinaryShift)) tests hdense hsup hBary hEval hBirk
  exact ⟨μ,G,M ∘ σ,hG,hgen,hErg,hμpos⟩

end
end MoreiraVersteegenGrowth
