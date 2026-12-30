module
public import problems.moreira_versteegen_sumset_growth.lean.Symbolic
public import problems.moreira_versteegen_sumset_growth.lean.MainTransfer
public import problems.moreira_versteegen_sumset_growth.lean.RichStep
public import problems.moreira_versteegen_sumset_growth.lean.PhaseClassical

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory
open scoped ENNReal

/-- Availability of the unchanged qualitative relative-product data: the
hypotheses are exactly the invariance, ergodicity and equal face marginals of
a Li–Su cube datum. This is a package of their Kronecker-factor data,
Lemmas 2.13–2.15, 2.17, 2.19, and Proposition 2.23's identities (6)–(8),
not their rebasing lemma or any growth-aware cube conclusion.

Source: Li & Su, Solutions to several problems on infinite sumset
configurations, arXiv:2610.39637v1, §§2.4–2.8.
-/
def LiSuRelativeAvailability {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (T : ℤ → X → X) : Prop :=
  ∀ (m : ℕ) (mass : Measure (Cube X m)),
    IsProbabilityMeasure mass → Ergodic (cubeAction T 1) mass →
    (∀ i : Fin m, mass.map (cubeLower i) = mass.map (cubeUpper i)) →
    Nonempty (CubeRelativeInputs T mass)

/-- Starting with the literal ordinary positive density assumption, construct
one positive-target invariant base measure and every finite-dimensional
prefix-rich cube datum. All dimensions use the same base measure and point.
Only classical ergodic facts and unchanged qualitative relative products enter
the hypotheses; the changed rebasing operation is the proved rich one. -/
theorem symbolic_all_cube_data (inputs : UniversalErgodicInputs.{0})
    (relative : LiSuRelativeAvailability symbolicShift)
    (A : Set ℕ) (H : ℕ → ℕ) (hA : 0 < ordinaryUpperDensity A) (hH : Sublinear H) :
    ∃ μ : ProbabilityMeasure BinaryShift, 0 < (μ : Measure BinaryShift) symbolicEvent ∧
      ∀ m : ℕ, Nonempty (RichCubeDatum symbolicShift (μ : Measure BinaryShift)
        (symbolicPoint A) (fun n => max 1 (H n)) m) := by
  obtain ⟨μ,F,M,hr,hg,he,hpos⟩ :=
    symbolic_initial_ergodic (inputs BinaryShift) A H hA hH
  refine ⟨μ,hpos,cube_datum_iterate (cube_datum_zero symbolicShift symbolicShift_continuous
    μ (symbolicPoint A) _ F M hr he hg) ?_⟩
  intro m d
  obtain ⟨rel⟩ := relative m d.mass d.prob d.ergodic d.face
  exact cube_datum_step d symbolicShift_continuous symbolicShift_add symbolicShift_zero
    (fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (H n))) rel inputs

#print axioms symbolic_all_cube_data

end MoreiraVersteegenGrowth
