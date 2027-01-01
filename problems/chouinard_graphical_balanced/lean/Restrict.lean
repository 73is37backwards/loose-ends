module
public import problems.chouinard_graphical_balanced.lean.Weighted
public import problems.chouinard_graphical_balanced.lean.Transfer
@[expose] public section

namespace Chouinard
open Finset
open Chouinard.Sharp

/-- Lower-level subgraphs commute with an injective embedding of the edges. -/
theorem lower_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (q : ℕ) (f : α ↪ β) (R : Finset α) :
    lower q (R.map f) = (lower q R).map (Finset.mapEmbedding f).toEmbedding := by
  ext T
  simp only [lower,mem_filter,mem_powerset,mem_map]
  constructor
  · intro ⟨hsub,hbounds⟩
    have ht : T ∈ (R.map f).powersetCard T.card := mem_powersetCard.mpr ⟨hsub,rfl⟩
    rw [powersetCard_map] at ht
    obtain ⟨S,hS,rfl⟩ := mem_map.mp ht
    refine ⟨S,⟨(mem_powersetCard.mp hS).1,?_⟩,rfl⟩
    simpa [mapEmbedding_apply] using hbounds
  · rintro ⟨S,⟨hS,hbounds⟩,rfl⟩
    change S.map f ⊆ R.map f ∧ _
    exact ⟨map_subset_map.mpr hS,by simpa [mapEmbedding_apply] using hbounds⟩

/-- The weighted sum is unchanged when the containing graph is embedded and
its predicate is pulled back. -/
theorem lowerWeight_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (q : ℕ) (f : α ↪ β) (x : Finset β → ℝ) (H : Finset α) :
    lowerWeight q x (H.map f) = lowerWeight q (fun G => x (G.map f)) H := by
  unfold lowerWeight
  rw [lower_map,Finset.sum_map]
  apply sum_congr rfl
  intro T _
  simp [mapEmbedding_apply]

/-- Carry binary weighted constraints to a fixed finite set of vertices. -/
theorem restrict_lower_binary {n m q : ℕ} (f : Fin m ↪ Fin n)
    (x : Graph n → ℝ)
    (hrow : ∀ H : Graph n, H.card=q-1 → lowerWeight q x H=0 ∨ lowerWeight q x H=1) :
    ∀ H : Graph m, H.card=q-1 →
        lowerWeight q (fun G => x (G.map (edgeEmb f))) H = 0 ∨
        lowerWeight q (fun G => x (G.map (edgeEmb f))) H = 1 := by
  intro H hH
  have h := hrow (H.map (edgeEmb f)) (by simpa using hH)
  rw [lowerWeight_map] at h
  exact h

end Chouinard
