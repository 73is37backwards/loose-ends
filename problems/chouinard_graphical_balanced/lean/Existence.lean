module
public import problems.chouinard_graphical_balanced.lean.Construction
public import problems.chouinard_graphical_balanced.lean.Examples
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

structure MixedGraphicalDesign (n t lambda : ℕ) (D : Finset (Graph n)) : Prop where
  invariant : ∀ (p : Equiv.Perm (Fin n)) (B : Graph n), relabel p B ∈ D ↔ B ∈ D
  larger : ∀ B∈D, t < B.card
  incidence : ∀ T : Graph n, T.card=t → (D.filter (T ⊆ ·)).card=lambda
  properLevels : ∀ k, t<k → k≤n.choose 2 → ∃ B:Graph n, B.card=k ∧ B∉D
  mixed : (∃ B∈D, B.card=t+1) ∧ (∃ B∈D, B.card=t+2)

/-- The complements of seven-edge graphs with a four-clique and of eight-edge
graphs without one form a simple, nontrivial graphical design with index 9.
The two allowed block sizes are both realized but neither level is complete. -/
theorem chouinard (n : ℕ) (hn : 6 ≤ n) :
    ∃ D : Finset (Graph n), MixedGraphicalDesign n (n.choose 2-9) 9 D := by
  have hN : 9 ≤ n.choose 2 := (show 9 ≤ Nat.choose 6 2 by decide).trans (Nat.choose_le_choose 2 hn)
  refine ⟨blocks n, ⟨blocks_invariant, ?_, replicated_nine hn, ?_, ?_⟩⟩
  · intro B hB
    rcases size_blocks hB with h|h <;> omega
  · intro k hlow hhi
    by_cases h7 : k=n.choose 2-7
    · obtain ⟨_,G,hG,hno⟩ := examples_six n hn 7 (by simp)
      refine ⟨Gᶜ,by rw [card_compl,card_edge,hG]; omega,?_⟩
      intro hm
      have hh := mem_blocks.mp hm
      simp only [compl_compl] at hh
      rcases hh with ⟨_,hf⟩|⟨hf,_⟩
      · exact hno hf
      · omega
    by_cases h8 : k=n.choose 2-8
    · obtain ⟨⟨G,hG,hy⟩,_⟩ := examples_six n hn 8 (by simp)
      refine ⟨Gᶜ,by rw [card_compl,card_edge,hG]; omega,?_⟩
      intro hm
      have hh := mem_blocks.mp hm
      simp only [compl_compl] at hh
      rcases hh with ⟨hf,_⟩|⟨_,hf⟩
      · omega
      · exact hf hy
    have hk : k ≤ (Finset.univ : Graph n).card := by simpa [card_edge] using hhi
    obtain ⟨B,hsub,hB⟩ := exists_subset_card_eq hk
    refine ⟨B,hB,?_⟩
    intro hb
    rcases size_blocks hb with h|h <;> omega
  · obtain ⟨_,G,hG,hno⟩ := examples_six n hn 8 (by simp)
    obtain ⟨⟨H,hH,hy⟩,_⟩ := examples_six n hn 7 (by simp)
    refine ⟨⟨Gᶜ,mem_blocks.mpr (Or.inr (by simpa using And.intro hG hno)),?_⟩,
      ⟨Hᶜ,mem_blocks.mpr (Or.inl (by simpa using And.intro hH hy)),?_⟩⟩
    · rw [card_compl,card_edge,hG]; omega
    · rw [card_compl,card_edge,hH]; omega

/-- The asserted strengths are unbounded, with the same replication index nine. -/
theorem chouinard_unbounded (M : ℕ) :
    ∃ n t : ℕ, 6 ≤ n ∧ M ≤ t ∧
      ∃ D : Finset (Graph n), MixedGraphicalDesign n t 9 D := by
  let n := M+10
  have hn : 6 ≤ n := by dsimp [n]; omega
  have he : n.choose 2 = (n-1).choose 1 + (n-1).choose 2 := by
    have hh : n = (n-1)+1 := by omega
    nth_rw 1 [hh]
    exact Nat.choose_succ_succ' _ _
  rw [Nat.choose_one_right] at he
  refine ⟨n,n.choose 2-9,hn,?_,chouinard n hn⟩
  dsimp [n] at he ⊢
  omega

end Chouinard
