module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace Chouinard
open Finset

abbrev Edge (n : ℕ) := {e : Finset (Fin n) // e.card = 2}
abbrev Graph (n : ℕ) := Finset (Edge n)

noncomputable def cliqueEdges {n : ℕ} (S : Finset (Fin n)) : Graph n :=
  Finset.univ.filter (fun e => e.val ⊆ S)

noncomputable def cliques {n : ℕ} : Finset (Graph n) :=
  (Finset.univ.powersetCard 4).image cliqueEdges

def hasK4 {n : ℕ} (G : Graph n) : Prop :=
  ∃ S : Finset (Fin n), S.card = 4 ∧ cliqueEdges S ⊆ G

noncomputable def relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) : Graph n :=
  G.image (fun e ↦ ⟨e.val.map p.toEmbedding, by simp [e.property]⟩)

theorem mem_cliqueEdges {n : ℕ} {S : Finset (Fin n)} {e : Edge n} :
    e ∈ cliqueEdges S ↔ e.val ⊆ S := by simp [cliqueEdges]

theorem card_cliqueEdges {n : ℕ} (S : Finset (Fin n)) :
    (cliqueEdges S).card = S.card.choose 2 := by
  let f : Edge n ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (cliqueEdges S).map f = S.powersetCard 2 := by
    ext x
    simp only [mem_map,mem_powersetCard]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨mem_cliqueEdges.mp he,e.property⟩
    · rintro ⟨hx,hc⟩
      exact ⟨⟨x,hc⟩,mem_cliqueEdges.mpr hx,rfl⟩
  rw [← card_powersetCard,← he,card_map]

theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  have hu : cliqueEdges (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext e
    simp [mem_cliqueEdges]
  have hc := card_cliqueEdges (Finset.univ : Finset (Fin n))
  rw [hu] at hc
  simpa only [card_univ, Fintype.card_fin] using hc

theorem clique_inter {n : ℕ} (S T : Finset (Fin n)) :
    cliqueEdges S ∩ cliqueEdges T = cliqueEdges (S ∩ T) := by
  ext e
  simp only [mem_inter, mem_cliqueEdges]
  exact ⟨fun ⟨hs,ht⟩ x hx => mem_inter.mpr ⟨hs hx,ht hx⟩,
    fun h => ⟨fun _ hx => (mem_inter.mp (h hx)).1,fun _ hx => (mem_inter.mp (h hx)).2⟩⟩

theorem clique_union_lower {n : ℕ} {S T : Finset (Fin n)}
    (hs:S.card=4) (ht:T.card=4) (hne:cliqueEdges S ≠ cliqueEdges T) :
    9 ≤ (cliqueEdges S ∪ cliqueEdges T).card := by
  have hst : S ≠ T := fun h => hne (congrArg cliqueEdges h)
  have hI : (S∩T).card < 4 := by
    have := card_le_card (inter_subset_left : S∩T ⊆ S)
    by_contra! h
    have e : S∩T=S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub : S ⊆ T := by rw [← e]; exact inter_subset_right
    exact hst (eq_of_subset_of_card_le hsub (by omega))
  have hi : (cliqueEdges S ∩ cliqueEdges T).card ≤ 3 := by
    rw [clique_inter,card_cliqueEdges]
    exact (Nat.choose_le_choose 2 (show (S∩T).card ≤ 3 by omega)).trans (by decide)
  have hun := card_union_add_card_inter (cliqueEdges S) (cliqueEdges T)
  have hcS := card_cliqueEdges S
  have hcT := card_cliqueEdges T
  rw [hs] at hcS
  rw [ht] at hcT
  have he : Nat.choose 4 2 = 6 := by decide
  rw [he] at hcS hcT
  omega

end Chouinard
