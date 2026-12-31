module

public import Mathlib.Analysis.Convex.Birkhoff

@[expose] public section

namespace DenseCyclicSums

open scoped BigOperators
open Finset Matrix

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

/-- Pad a rectangular substochastic matrix to a doubly stochastic matrix. -/
def paddedMatrix (p : Y → Z → ℝ) : Matrix (Y ⊕ Z) (Y ⊕ Z) ℝ
  | .inl y, .inl y' => if y = y' then 1 - ∑ z, p y z else 0
  | .inl y, .inr z => p y z
  | .inr z, .inl y => p y z
  | .inr z, .inr z' => if z = z' then 1 - ∑ y, p y z else 0

lemma paddedMatrix_doublyStochastic (p : Y → Z → ℝ)
    (hp : ∀ y z, 0 ≤ p y z) (hr : ∀ y, ∑ z, p y z ≤ 1)
    (hc : ∀ z, ∑ y, p y z ≤ 1) :
    paddedMatrix p ∈ doublyStochastic ℝ (Y ⊕ Z) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp only [paddedMatrix]
    · split
      · exact sub_nonneg.mpr (hr _)
      · exact le_rfl
    · exact hp _ _
    · exact hp _ _
    · split
      · exact sub_nonneg.mpr (hc _)
      · exact le_rfl
  · intro a
    cases a with
    | inl y => simp [Fintype.sum_sum_type, paddedMatrix]
    | inr z => simp [Fintype.sum_sum_type, paddedMatrix]
  · intro b
    cases b with
    | inl y => simp [Fintype.sum_sum_type, paddedMatrix, eq_comm]
    | inr z => simp [Fintype.sum_sum_type, paddedMatrix, eq_comm]

/-- Retain a true rectangular edge only if it has positive input weight. -/
def sampledEdge (p : Y → Z → ℝ) (σ : Equiv.Perm (Y ⊕ Z)) (y : Y) (z : Z) : Prop :=
  0 < p y z ∧ σ (.inl y) = .inr z

noncomputable instance sampledEdgeDecidable (p : Y → Z → ℝ) (σ : Equiv.Perm (Y ⊕ Z))
    (y : Y) (z : Z) : Decidable (sampledEdge p σ y z) :=
  Classical.propDecidable _

noncomputable def sampledEdges (p : Y → Z → ℝ) (σ : Equiv.Perm (Y ⊕ Z)) :
    Finset (Y × Z) := by
  classical
  exact univ.filter (fun e => sampledEdge p σ e.1 e.2)

omit [DecidableEq Y] [DecidableEq Z] in
@[simp] lemma mem_sampledEdges (p : Y → Z → ℝ) (σ : Equiv.Perm (Y ⊕ Z)) (y : Y) (z : Z) :
    (y,z) ∈ sampledEdges p σ ↔ sampledEdge p σ y z := by
  classical
  simp [sampledEdges]

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
lemma sampledEdge_left_unique {p : Y → Z → ℝ} {σ : Equiv.Perm (Y ⊕ Z)}
    {y : Y} {z z' : Z} (h : sampledEdge p σ y z) (h' : sampledEdge p σ y z') : z = z' := by
  exact Sum.inr.inj (h.2.symm.trans h'.2)

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
lemma sampledEdge_right_unique {p : Y → Z → ℝ} {σ : Equiv.Perm (Y ⊕ Z)}
    {y y' : Y} {z : Z} (h : sampledEdge p σ y z) (h' : sampledEdge p σ y' z) : y = y' := by
  exact Sum.inl.inj (σ.injective (h.2.trans h'.2.symm))

/-- Finite mixture of partial matchings with exactly the specified edge marginals.
This is derived from Mathlib's Birkhoff theorem, not an external premise. -/
theorem bipartite_sampling (p : Y → Z → ℝ)
    (hp : ∀ y z, 0 ≤ p y z) (hr : ∀ y, ∑ z, p y z ≤ 1)
    (hc : ∀ z, ∑ y, p y z ≤ 1) :
    ∃ q : Equiv.Perm (Y ⊕ Z) → ℝ,
      (∀ σ, 0 ≤ q σ) ∧ (∑ σ, q σ = 1) ∧
      ∀ y z, (∑ σ, q σ * (if sampledEdge p σ y z then 1 else 0)) = p y z := by
  classical
  obtain ⟨q,hq,hq1,hmat⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (paddedMatrix_doublyStochastic p hp hr hc)
  refine ⟨q,hq,hq1,?_⟩
  intro y z
  by_cases h : 0 < p y z
  · have hh := congrArg (fun M : Matrix (Y ⊕ Z) (Y ⊕ Z) ℝ => M (.inl y) (.inr z)) hmat
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      paddedMatrix, sampledEdge, h, true_and] using hh
  · have hz : p y z = 0 := le_antisymm (le_of_not_gt h) (hp y z)
    simp [sampledEdge, hz]

end DenseCyclicSums
