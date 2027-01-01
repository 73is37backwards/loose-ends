module
public import problems.chouinard_graphical_balanced.lean.MixedDefs
public import problems.chouinard_graphical_balanced.lean.Existence
@[expose] public section
namespace Chouinard
open Finset

/-- The nontriviality conditions used by the strengthening agree with the
conditions of the original counterexample. -/
theorem mixed_to_nontrivial {n t lam : ℕ} {D : Finset (Graph n)}
    (h : MixedGraphicalDesign n t lam D) : NontrivialGraphicalDesign n t lam D := by
  have hcard (B : Graph n) : B.card ≤ n.choose 2 := by
    simpa [card_univ,card_edge] using (card_le_card (subset_univ B))
  refine ⟨h.incidence,?_,?_,h.invariant⟩
  · intro B hB
    refine ⟨h.larger B hB,?_⟩
    by_contra! hge
    have hb : B.card = n.choose 2 := le_antisymm (hcard B) hge
    obtain ⟨C,hC,hnot⟩ := h.properLevels (n.choose 2) (by rw [←hb]; exact h.larger B hB) le_rfl
    have hbU : B=univ := eq_of_subset_of_card_le (subset_univ B) (by simp [hb])
    have hcU : C=univ := eq_of_subset_of_card_le (subset_univ C) (by simp [hC])
    exact hnot (hcU.trans hbU.symm ▸ hB)
  · intro B hB
    exact h.properLevels B.card (h.larger B hB) (hcard B)

/-- There are nontrivial graphical designs of this index on arbitrarily many
vertices, with strength at least two. -/
def UnboundedGraphicalDesigns (lam : ℕ) : Prop :=
  ∀ M : ℕ, ∃ n t : ℕ, M ≤ n ∧ 2≤t ∧ t≤n.choose 2 ∧ ∃D : Finset (Graph n), NontrivialGraphicalDesign n t lam D

theorem unbounded_nine : UnboundedGraphicalDesigns 9 := by
  intro M
  let n := M+10
  have hn : 6≤n := by dsimp [n]; omega
  obtain ⟨D,hD⟩ := chouinard n hn
  refine ⟨n,n.choose 2-9,by dsimp [n];omega,?_,Nat.sub_le ..,D,mixed_to_nontrivial hD⟩
  have hN : 15 ≤ n.choose 2 := (show 15 ≤ Nat.choose 6 2 by decide).trans (Nat.choose_le_choose 2 hn)
  omega

end Chouinard
