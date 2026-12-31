module
public import problems.moreira_versteegen_sumset_growth.lean.MainDynamics
public import problems.moreira_versteegen_sumset_growth.lean.RichCubeClaimB
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

/-- External qualitative availability from Li & Su, "Solutions to several
problems on infinite sumset configurations", arXiv:2610.39637v1 (2026),
https://arxiv.org/abs/2610.39637.

For each ergodic cube probability with equal face marginals, choose its
Kronecker factors jointly with their relative-product and correlation data.
The exact interfaces expose the relative-product marginal/ergodicity
identities of Lemmas 2.13–2.14, the generic-pairs SUBSEQUENCE in Lemma 2.15,
graph and joint-support Lemmas 2.17/2.19, and Proposition 2.23's identities
(6)–(8). The correlation fields are the qualitative analytic assertions in
the proof of Proposition 2.22, Claim B: the structured integral is positive,
is stable under phase translations by Haar-translation continuity in L¹,
decomposes the indicator correlation, and the weak part has vanishing mean
absolute correlation along every ordinary Følner sequence (Lemmas 2.8(c)
and 2.6(d)).

We require **joint** existence because a merely measurable rotation factor
need not be maximal Kronecker. The choices have no H, chosen endpoints,
rich sequence, growth-aware return sets, or cube-existence conclusions. -/
def LiSuAvailability {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (T : ℤ → X → X) : Prop :=
  ∀ (m : ℕ) (mass : Measure (Cube X m)),
    IsProbabilityMeasure mass → Ergodic (cubeAction T 1) mass →
    (∀ i : Fin m, mass.map (cubeLower i) = mass.map (cubeUpper i)) →
    ∃ rel : CubeRelativeInputs T mass, Nonempty (CubeCorrelationInputs rel)

/-- The relative-product choices alone suffice for the datum induction. -/
theorem LiSuAvailability.relative {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {T : ℤ → X → X}
    (h : LiSuAvailability T) : LiSuRelativeAvailability T := by
  intro m mass hp he hf
  obtain ⟨rel,_⟩ := h m mass hp he hf
  exact ⟨rel⟩

/-- Strong form of Moreira–Versteegen Question 9.6, with individually unbounded
limsup of the prescribed ordinary-prefix ratios, not simultaneous endpoints.

The standard external inputs (the type UniversalErgodicInputs) are:
* separability of the continuous real functions of a compact metrizable
  space (sup norm);
* ordinary ergodic decomposition, as a law on probability measures whose
  barycenter is the original invariant probability and whose components
  are a.e. ergodic (Viana–Oliveira, Foundations of Ergodic Theory,
  Cambridge 2016, Theorem 5.1.3, DOI 10.1017/CBO9781316422601; Hochman,
  Notes on Ergodic Theory, Theorem 3.8.4);
* Birkhoff's pointwise ergodic theorem for the ordinary initial-segment
  forward averages of an ergodic probability (Hochman, Theorem 4.3.1,
  https://www.math.huji.ac.il/~mhochman/courses/ergodic-theory-2012/notes.final.pdf).

All weak empirical compactness, invariance, projection onto the ergodic
base, supported component selection, rich rebasing, phase returns, cube
induction, simultaneous positive-measure return blocks, and batch sumset
construction are derived here in the imported modules. In particular no
growth-aware correspondence principle, rich cube existence, or selection
of positive-density subsets with a prescribed growth rate is assumed.
The remaining qualitative Li–Su premises are given by LiSuAvailability.
-/
theorem moreira_versteegen_q96_strong
    (inputs : UniversalErgodicInputs.{0}) (liSu : LiSuAvailability symbolicShift)
    (A : Set ℕ) (H : ℕ → ℕ) (hA : 0 < ordinaryUpperDensity A)
    (hH : Sublinear H) (k : ℕ) (hk : 0 < k) :
    GrowthConclusion A H k := by
  let _ : MetricSpace BinaryShift := TopologicalSpace.metrizableSpaceMetric _
  cases k with
  | zero => omega
  | succ m =>
      obtain ⟨μ,hpos,hdata⟩ := symbolic_all_cube_data inputs liSu.relative A H hA hH
      obtain ⟨d⟩ := hdata m
      obtain ⟨rel,⟨corr⟩⟩ := liSu m d.mass d.prob d.ergodic d.face
      have hh : ∀ n : ℕ, 1 ≤ max 1 (H n) := fun _ => le_max_left _ _
      have hB := ballClaimB_of_datum d hh symbolicShift_continuous symbolicShift_add
        symbolicShift_zero rel corr (inputs (Cube BinaryShift m))
        (fun i => inputs (Cube BinaryShift m × (rel.faces i).group))
      exact growthConclusion_of_datum A H d symbolicEvent
        symbolicShift_zero symbolicShift_add symbolicShift_continuous
        symbolicEvent_clopen.2 hpos (fun n hn ht => (symbolic_nat_hit A hn).mp ht) hB

/-- The literal original Question 9.6, Moreira & Versteegen, "Growth rates for
infinite sumsets in sets with positive density", arXiv:2612.30790v1 §9.
The positivity of H is imposed only on positive integer endpoints, and no
condition on the value at zero is necessary. A has positive ORDINARY upper
density. Every summand is infinite and all sums with one element from each
summand lie in A. The individual growth limsup is positive as requested. -/
theorem moreira_versteegen_q96
    (inputs : UniversalErgodicInputs.{0}) (liSu : LiSuAvailability symbolicShift)
    (A : Set ℕ) (H : ℕ → ℕ) (hA : 0 < ordinaryUpperDensity A)
    (hH : Sublinear H) (hHpos : ∀ n : ℕ, 0 < n → 0 < H n)
    (k : ℕ) (hk : 0 < k) :
    ∃ B : Fin k → Set ℕ,
      (∀ i, 0 < limsup (fun n => (prefixCount (B i) n : ℝ≥0∞) / (H n : ℝ≥0∞)) atTop) ∧
      (∀ i, (B i).Infinite) ∧ (∀ i x, x ∈ B i → 0 < x) ∧
      ∀ b : Fin k → ℕ, (∀ i, b i ∈ B i) → (∑ i, b i) ∈ A :=
  (moreira_versteegen_q96_strong inputs liSu A H hA hH k hk).source hHpos

#print axioms LiSuAvailability.relative
#print axioms moreira_versteegen_q96_strong
#print axioms moreira_versteegen_q96

end MoreiraVersteegenGrowth
