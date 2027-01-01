module
public import problems.chouinard_graphical_balanced.lean.Graph
@[expose] public section
namespace Chouinard
open Finset

/-- The embedding of a small fixed vertex set into a sufficiently large one. -/
def emb6 (n : ℕ) (hn : 6 ≤ n) : Fin 6 ↪ Fin n := Fin.castLEEmb hn

def edgeEmb {n m : ℕ} (f : Fin m ↪ Fin n) : Edge m ↪ Edge n where
  toFun e := ⟨e.val.map f, by simpa using e.property⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    exact Finset.map_injective f (congrArg Subtype.val h)

/-- Every vertex of a four-clique belongs to some edge of the clique. -/
theorem vertex_in_clique_edge {n : ℕ} {S : Finset (Fin n)} (hs : S.card = 4)
    {v : Fin n} (hv : v ∈ S) : ∃ e ∈ cliqueEdges S, v ∈ e.val := by
  have hnon : (S.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv, hs]
    decide
  obtain ⟨w, hw⟩ := hnon
  obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
  let e : Edge n := ⟨{v,w}, by simp [Ne.symm hwv]⟩
  refine ⟨e, mem_cliqueEdges.mpr ?_, by simp [e]⟩
  intro x hx
  simp [e] at hx
  rcases hx with rfl | rfl
  · exact hv
  · exact hw

/-- Mapping along a vertex embedding preserves the complete set of clique edges. -/
theorem map_cliqueEdges {n m : ℕ} (f : Fin m ↪ Fin n) (S : Finset (Fin m)) :
    (cliqueEdges S).map (edgeEmb f) = cliqueEdges (S.map f) := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    apply mem_cliqueEdges.mpr
    change a.val.map f ⊆ S.map f
    exact Finset.map_subset_map.mpr (mem_cliqueEdges.mp ha)
  · simp [card_cliqueEdges]

/-- Reflect existence of a four-clique under an embedding. -/
theorem map_hasK4_iff {n m : ℕ} (f : Fin m ↪ Fin n) (G : Graph m) :
    hasK4 (G.map (edgeEmb f)) ↔ hasK4 G := by
  constructor
  · rintro ⟨S, hS, hsub⟩
    have hRange : S ⊆ (Finset.univ : Finset (Fin m)).map f := by
      intro v hv
      obtain ⟨e, he, hve⟩ := vertex_in_clique_edge hS hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (hsub he)
      change v ∈ a.val.map f at hve
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hve
      exact mem_map.mpr ⟨u,mem_univ _,rfl⟩
    let T := (Finset.univ : Finset (Fin m)).filter (fun u => f u ∈ S)
    have hTS : T.map f = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
        exact (mem_filter.mp hu).2
      · intro hv
        obtain ⟨u, hu, rfl⟩ := mem_map.mp (hRange hv)
        exact mem_map.mpr ⟨u,mem_filter.mpr ⟨hu,hv⟩,rfl⟩
    refine ⟨T, ?_, ?_⟩
    · rw [← hTS, card_map] at hS
      exact hS
    · apply (Finset.map_subset_map (s₁ := cliqueEdges T) (s₂ := G) (f := edgeEmb f)).mp
      rw [map_cliqueEdges, hTS]
      exact hsub
  · rintro ⟨S,hS,hsub⟩
    refine ⟨S.map f, by simpa using hS, ?_⟩
    rw [← map_cliqueEdges]
    exact Finset.map_subset_map.mpr hsub


/-- Four explicit graphs on six vertices; two are bipartite, two contain K4. -/
def e6 (a b : Fin 6) (h : a ≠ b) : Edge 6 := ⟨{a,b}, by simp [h]⟩
def yes7 : Graph 6 := {e6 0 1 (by decide), e6 0 2 (by decide), e6 0 3 (by decide),
    e6 1 2 (by decide), e6 1 3 (by decide), e6 2 3 (by decide), e6 4 5 (by decide)}
def yes8 : Graph 6 := insert (e6 0 4 (by decide)) yes7
def no7 : Graph 6 := {e6 0 3 (by decide), e6 0 4 (by decide), e6 0 5 (by decide),
  e6 1 3 (by decide), e6 1 4 (by decide), e6 1 5 (by decide), e6 2 3 (by decide)}
def no8 : Graph 6 := insert (e6 2 4 (by decide)) no7

private theorem yes7clique : hasK4 yes7 := by
  refine ⟨{0,1,2,3}, by decide, ?_⟩
  decide
private theorem yes8clique : hasK4 yes8 := by
  obtain ⟨S,hS,hsub⟩ := yes7clique
  exact ⟨S,hS,hsub.trans (by simp [yes8])⟩
private theorem no8clique : ¬ hasK4 no8 := by
  have h : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4, ¬ cliqueEdges S ⊆ no8 := by
    decide
  rintro ⟨S,hS,hsub⟩
  exact h S (mem_powersetCard.mpr ⟨subset_univ _,hS⟩) hsub
private theorem no7clique : ¬ hasK4 no7 := by
  rintro ⟨S,hS,hsub⟩
  exact no8clique ⟨S,hS,hsub.trans (by simp [no8])⟩

theorem examples_six (n : ℕ) (hn : 6 ≤ n) : ∀ k ∈ ({7,8}:Finset ℕ),
    (∃ G:Graph n,G.card=k ∧ hasK4 G) ∧ (∃ G:Graph n,G.card=k ∧ ¬ hasK4 G) := by
  intro k hk
  let f := edgeEmb (emb6 n hn)
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨⟨yes7.map f, by rw [card_map]; decide, (map_hasK4_iff (emb6 n hn) yes7).mpr yes7clique⟩,
      ⟨no7.map f, by rw [card_map]; decide, fun h => no7clique ((map_hasK4_iff (emb6 n hn) no7).mp h)⟩⟩
  · exact ⟨⟨yes8.map f, by rw [card_map]; decide, (map_hasK4_iff (emb6 n hn) yes8).mpr yes8clique⟩,
      ⟨no8.map f, by rw [card_map]; decide, fun h => no8clique ((map_hasK4_iff (emb6 n hn) no8).mp h)⟩⟩

end Chouinard
