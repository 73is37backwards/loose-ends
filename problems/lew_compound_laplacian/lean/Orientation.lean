module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace LewEnergy

open scoped BigOperators

/-- Tie breaking with vertex order keeps exactly one copy of each undirected edge,
without depending on its (possibly negative) energy. -/
def before {ι : Type*} [LinearOrder ι] (p : ι → ℝ) (i j : ι) : Prop :=
  p i < p j ∨ (p i = p j ∧ i < j)

theorem before_le {ι : Type*} [LinearOrder ι] {p : ι → ℝ} {i j : ι}
    (h : before p i j) : p i ≤ p j := h.elim LT.lt.le (fun x ↦ x.1.le)

theorem before_asymm {ι : Type*} [LinearOrder ι] {p : ι → ℝ} {i j : ι}
    (h : before p i j) : ¬before p j i := by
  rintro (ha | ⟨hb,hc⟩)
  · exact (not_lt_of_ge (before_le h)) ha
  · rcases h with ha | ⟨_,hd⟩
    · exact (ne_of_lt ha) hb.symm
    · exact lt_asymm hd hc

theorem before_total {ι : Type*} [LinearOrder ι] (p : ι → ℝ) {i j : ι} (h : i ≠ j) :
    before p i j ∨ before p j i := by
  rcases lt_trichotomy (p i) (p j) with ha | hb | hc
  · exact Or.inl (Or.inl ha)
  · rcases lt_or_gt_of_ne h with h1 | h2
    · exact Or.inl (Or.inr ⟨hb,h1⟩)
    · exact Or.inr (Or.inr ⟨hb.symm,h2⟩)
  · exact Or.inr (Or.inl hc)

/-- The oriented sum equals half of the usual symmetric full edge sum. This identity
holds for arbitrary signed weights. -/
theorem sum_oriented {ι : Type*} [LinearOrder ι] (U : Finset ι) (p : ι → ℝ)
    (A : ι → ι → Prop) [DecidableRel A] [DecidableRel (before p)] (w : ι → ι → ℝ)
    (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i) (hws : ∀ i j, w i j = w j i) :
    2*(∑ i ∈ U, ∑ j ∈ U.filter (fun j => A i j ∧ before p i j), w i j) =
      ∑ i ∈ U, ∑ j ∈ U, if A i j then w i j else 0 := by
  classical
  let f : ι → ι → ℝ := fun i j ↦ if A i j ∧ before p i j then w i j else 0
  have hpair (i j : ι) : (if A i j then w i j else 0) = f i j + f j i := by
    dsimp [f]
    by_cases h : A i j
    · have h' := (hsym i j).mp h
      have hij : i ≠ j := by rintro rfl; exact hirr i h
      rcases before_total p hij with h1 | h2
      · simp [h, h', h1, before_asymm h1]
      · simp [h, h', h2, before_asymm h2, hws i j]
    · have h' := mt (hsym i j).mpr h
      simp [h, h']
  have hswap : (∑ i ∈ U, ∑ j ∈ U, f j i) = ∑ i ∈ U, ∑ j ∈ U, f i j := Finset.sum_comm
  simp only [Finset.sum_filter]
  change 2*(∑ i ∈ U, ∑ j ∈ U, f i j) = _
  simp_rw [hpair]
  simp only [Finset.sum_add_distrib, hswap, two_mul]

end LewEnergy

#print axioms LewEnergy.sum_oriented
