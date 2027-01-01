module
public import problems.chouinard_graphical_balanced.lean.Counting
public import problems.chouinard_graphical_balanced.lean.Complement
public import problems.chouinard_graphical_balanced.lean.Invariant
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

noncomputable def blocks (n : ℕ) : Finset (Graph n) :=
  Finset.univ.filter (fun B => (Bᶜ.card=7 ∧ hasK4 Bᶜ) ∨ (Bᶜ.card=8 ∧ ¬ hasK4 Bᶜ))

theorem mem_blocks {n : ℕ} {B : Graph n} :
    B ∈ blocks n ↔ (Bᶜ.card=7 ∧ hasK4 Bᶜ) ∨ (Bᶜ.card=8 ∧ ¬ hasK4 Bᶜ) := by
  simp [blocks]

theorem blocks_invariant {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Graph n) :
    relabel p B ∈ blocks n ↔ B ∈ blocks n := by
  rw [mem_blocks,mem_blocks,relabel_eq_map,←map_complement]
  simp [hasK4_map_iff]

theorem clique_shadows {n : ℕ} (R : Graph n) (hR : R.card=9) :
    ((R.powersetCard 7).filter hasK4).card = ((R.powersetCard 8).filter hasK4).card := by
  let C := (cliques (n:=n)).filter (· ⊆ R)
  have hc : ∀ c ∈ C, c.card=6 ∧ c⊆R := by
    intro c h
    obtain ⟨hm,hs⟩ := mem_filter.mp h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hm
    have hh := (mem_powersetCard.mp hS).2
    exact ⟨by rw [card_cliqueEdges,hh]; decide,hs⟩
  have sep : ∀ c∈C,∀ d∈C,c≠d → 9 ≤ (c∪d).card := by
    intro c h d hd hne
    obtain ⟨S,hS,rfl⟩ := mem_image.mp (mem_filter.mp h).1
    obtain ⟨T,hT,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
    exact clique_union_lower (mem_powersetCard.mp hS).2 (mem_powersetCard.mp hT).2 hne
  have he (j : ℕ) : (R.powersetCard j).filter hasK4 =
      (R.powersetCard j).filter (fun t => ∃ c ∈ C, c ⊆ t) := by
    ext G
    simp only [mem_filter]
    constructor
    · rintro ⟨hG, S,hS,hsub⟩
      refine ⟨hG,cliqueEdges S,?_,hsub⟩
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,rfl⟩,
        hsub.trans (mem_powersetCard.mp hG).1⟩
    · rintro ⟨hG,c,hcm,hsub⟩
      obtain ⟨S,hS,rfl⟩ := mem_image.mp (mem_filter.mp hcm).1
      exact ⟨hG,S,(mem_powersetCard.mp hS).2,hsub⟩
  rw [he 7,he 8]
  exact equal_seven_eight R C hR hc sep

theorem replicated_nine {n : ℕ} (hn : 6 ≤ n) (T : Graph n)
    (ht : T.card = n.choose 2 - 9) :
    ((blocks n).filter (T ⊆ ·)).card = 9 := by
  have hN : 9 ≤ n.choose 2 := (show 9 ≤ Nat.choose 6 2 by decide).trans (Nat.choose_le_choose 2 hn)
  have hR : Tᶜ.card=9 := by rw [card_compl,card_edge,ht]; omega
  have he := complement_count hasK4 T hR (clique_shadows Tᶜ hR)
  have hset : (blocks n).filter (T ⊆ ·) = (Finset.univ : Finset (Graph n)).filter
      (fun B => T ⊆ B ∧ ((Bᶜ.card=7 ∧ hasK4 Bᶜ) ∨ (Bᶜ.card=8 ∧ ¬ hasK4 Bᶜ))) := by
    ext B
    simp only [mem_filter,mem_blocks,mem_univ,true_and]
    tauto
  rw [hset]
  exact he

theorem size_blocks {n : ℕ} {B : Graph n} (hB: B∈blocks n) :
    B.card = n.choose 2-8 ∨ B.card = n.choose 2-7 := by
  have h := B.card_add_card_compl
  rw [card_edge] at h
  rcases mem_blocks.mp hB with ⟨h₇,_⟩|⟨h₈,_⟩
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

end Chouinard
