module
public import problems.ulam_schreier_symmetric_subgroups.lean.Necessity
public import problems.ulam_schreier_symmetric_subgroups.lean.Sufficiency
@[expose] public section

namespace UlamSchreier
open Set MeasurableSpace Cardinal

/-- Exact characterization for the rational direct sum on an infinite index set
of cardinality at most continuum. -/
theorem allSymmetricGenerated_iff_kunen {α : Type} [Infinite α]
    (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    AllSymmetricGenerated (α →₀ ℚ) ↔ Kunen α :=
  ⟨kunen_of_allSymmetricGenerated hα, allSymmetricGenerated_of_kunen hα⟩

/-- A Hamel basis reindexed by the reals transfers the additive subgroup problem
to the rational direct sum. The dimension computation is internal to Mathlib. -/
theorem allSymmetricGenerated_real_iff_finsupp :
    AllSymmetricGenerated ℝ ↔ AllSymmetricGenerated (ℝ →₀ ℚ) := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hc : #(Module.Basis.ofVectorSpaceIndex ℚ ℝ) = #ℝ := by
    rw [B.mk_eq_rank'', Real.rank_rat_real, Cardinal.mk_real]
  let e := (Cardinal.eq.mp hc).some
  exact allSymmetricGenerated_congr (B.reindex e).repr.toAddEquiv

/-- The nontrivial negation-invariant version of Ulam–Schreier, Scottish Book
Problem 22 (Mauldin's correction), holds exactly when continuum is a Kunen cardinal. -/
theorem real_allSymmetricGenerated_iff_kunen :
    AllSymmetricGenerated ℝ ↔ Kunen ℝ :=
  allSymmetricGenerated_real_iff_finsupp.trans
    (allSymmetricGenerated_iff_kunen (le_of_eq Cardinal.mk_real))

/-- Equivalent literal formulation: every generated set is symmetric, and the
reverse implication for every real subset is exactly the continuum Kunen property. -/
theorem real_subgroup_sigma_iff_kunen :
    (∀ S : Set ℝ, @MeasurableSet ℝ (subgroupSigma ℝ) S ↔ NegInvariant S) ↔ Kunen ℝ := by
  rw [← real_allSymmetricGenerated_iff_kunen]
  constructor
  · intro h S hS
    exact (h S).mpr hS
  · intro h S
    exact ⟨generated_negInvariant, h S⟩

/-- The uncorrected all-subsets version of the original question is false. -/
theorem literal_problem22_negative :
    ¬ (∀ S : Set ℝ, @MeasurableSet ℝ (subgroupSigma ℝ) S) := by
  intro h
  have hn := generated_negInvariant (h {1})
  have hs : (1 : ℝ) ∈ ({1} : Set ℝ) := by simp
  have hbad := (hn 1).mp hs
  norm_num at hbad

end UlamSchreier
