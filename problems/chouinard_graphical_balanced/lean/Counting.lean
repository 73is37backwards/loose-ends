module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Chouinard
open Finset

/-- The upper shadows of the six-sets are disjoint at levels 7 and 8. -/
theorem covered_count {α : Type*} [DecidableEq α] (R : Finset α)
    (C : Finset (Finset α)) (hR : R.card = 9)
    (hC : ∀ c ∈ C, c.card = 6 ∧ c ⊆ R)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 9 ≤ (c ∪ d).card)
    (j : ℕ) (hj : 6 ≤ j) (hj' : j < 9) :
    ((R.powersetCard j).filter (fun t ↦ ∃ c ∈ C, c ⊆ t)).card =
      C.card * Nat.choose 3 (j-6) := by
  let F (c : Finset α) := (R.powersetCard j).filter (c ⊆ ·)
  have disj : (↑C : Set (Finset α)).PairwiseDisjoint F := by
    intro c hc d hd hne
    apply Finset.disjoint_left.mpr
    intro x hxc hxd
    have h₁ := Finset.mem_filter.mp hxc
    have h₂ := Finset.mem_filter.mp hxd
    have hu : c ∪ d ⊆ x := Finset.union_subset h₁.2 h₂.2
    have hh := Finset.card_le_card hu
    rw [(Finset.mem_powersetCard.mp h₁.1).2] at hh
    exact (Nat.not_le_of_lt hj') ((sep c hc d hd hne).trans hh)
  have he : (R.powersetCard j).filter (fun t ↦ ∃ c ∈ C, c ⊆ t) = C.biUnion F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, F]
    tauto
  rw [he, Finset.card_biUnion disj]
  apply Finset.sum_const_nat
  intro c hc
  obtain ⟨hc6,hcR⟩ := hC c hc
  dsimp only [F]
  rw [Finset.card_filter_powersetCard_subset c R j hcR (by omega), hR, hc6]

theorem equal_seven_eight {α : Type*} [DecidableEq α] (R : Finset α)
    (C : Finset (Finset α)) (hR : R.card = 9)
    (hC : ∀ c ∈ C, c.card = 6 ∧ c ⊆ R)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 9 ≤ (c ∪ d).card) :
    ((R.powersetCard 7).filter (fun t ↦ ∃ c ∈ C, c ⊆ t)).card =
    ((R.powersetCard 8).filter (fun t ↦ ∃ c ∈ C, c ⊆ t)).card := by
  rw [covered_count R C hR hC sep 7 (by decide) (by decide),
      covered_count R C hR hC sep 8 (by decide) (by decide)]
  congr 1
end Chouinard
