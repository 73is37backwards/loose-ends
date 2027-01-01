module
public import problems.chouinard_graphical_balanced.lean.MixedDefs
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- The vertex support of a finite edge set has at most twice as many vertices as edges. -/
noncomputable def graphVertices {n : ℕ} (G : Graph n) : Finset (Fin n) :=
  G.biUnion Subtype.val

theorem graphVertices_card {n : ℕ} (G : Graph n) :
    (graphVertices G).card ≤ 2*G.card := by
  calc
    (graphVertices G).card ≤ ∑ e ∈ G, e.val.card := Finset.card_biUnion_le
    _ = ∑ _e ∈ G, (2 : ℕ) := Finset.sum_congr rfl (fun e _ => e.property)
    _ = 2*G.card := by simp [Nat.mul_comm]

/-- Every graph whose support fits in an initial vertex set is the relabeling
of a graph on that smaller set. -/
theorem graph_small_relabel {n m : ℕ} (hmn : m ≤ n) (G : Graph n)
    (hm : 2*G.card ≤ m) : ∃ (H : Graph m) (p : Equiv.Perm (Fin n)),
      H.card = G.card ∧ relabel p G = H.map (edgeEmb (Fin.castLEEmb hmn)) := by
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hU : (graphVertices G).card ≤ m := (graphVertices_card G).trans hm
  obtain ⟨T, hUT, _, hT⟩ := Finset.exists_subsuperset_card_eq (subset_univ (graphVertices G)) hU
    (show m ≤ (univ : Finset (Fin n)).card by simpa using hmn)
  let S : Finset (Fin n) := (univ : Finset (Fin m)).map f
  have hS : S.card = m := by simp [S]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq T S (hT.trans hS.symm)
  let G' := relabel p G
  have hsup (e : Edge n) (he : e ∈ G') : e.val ⊆ S := by
    change e ∈ relabel p G at he
    rw [relabel_eq_map] at he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    change a.val.map p.toEmbedding ⊆ S
    rw [←hp, map_subset_map]
    exact (show a.val ⊆ graphVertices G from fun v hv => mem_biUnion.mpr ⟨a,ha,hv⟩).trans hUT
  let H : Graph m := univ.filter (fun e => edgeEmb f e ∈ G')
  have heq : H.map (edgeEmb f) = G' := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp ha).2
    · intro he
      let a := (univ : Finset (Fin m)).filter (fun x => f x ∈ e.val)
      have ha : a.map f = e.val := by
        ext v
        constructor
        · intro hv
          obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
          exact (mem_filter.mp hu).2
        · intro hv
          obtain ⟨u,_,rfl⟩ := mem_map.mp (hsup e he hv)
          exact mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
      have hac : a.card = 2 := by rw [←card_map f,ha,e.property]
      let a' : Edge m := ⟨a,hac⟩
      have hae : edgeEmb f a' = e := Subtype.ext ha
      exact mem_map.mpr ⟨a',mem_filter.mpr ⟨mem_univ _,hae ▸ he⟩,hae⟩
  refine ⟨H,p,?_,heq.symm⟩
  rw [←card_map (edgeEmb f),heq]
  change (relabel p G).card=G.card
  rw [relabel_eq_map,card_map]

/-- The extension of a small vertex permutation commutes with edge embedding. -/
theorem embedded_relabel {n m : ℕ} (f : Fin m ↪ Fin n) (p : Equiv.Perm (Fin m))
    (G : Graph m) :
    (relabel p G).map (edgeEmb f) = relabel (p.viaFintypeEmbedding f) (G.map (edgeEmb f)) := by
  rw [relabel_eq_map,relabel_eq_map,map_map,map_map]
  congr 1
  apply Function.Embedding.ext
  intro e
  apply Subtype.ext
  change (e.val.map p.toEmbedding).map f = (e.val.map f).map (p.viaFintypeEmbedding f).toEmbedding
  rw [map_map,map_map]
  congr 1
  apply Function.Embedding.ext
  intro v
  exact (Equiv.Perm.viaFintypeEmbedding_apply_image p f v).symm

/-- Restrict an invariant graph function to any initial vertex set. -/
theorem restrict_invariant {n m : ℕ} (f : Fin m ↪ Fin n) {β : Type*}
    (x : Graph n → β) (hx : ∀ p G, x (relabel p G) = x G) :
    ∀ p (G : Graph m), x ((relabel p G).map (edgeEmb f)) = x (G.map (edgeEmb f)) := by
  intro p G
  rw [embedded_relabel,hx]

/-- Transfer a statement known on every small graph to all relabelings. -/
theorem transfer_small_value {n m : ℕ} (hmn : m ≤ n) {β : Type*}
    (x : Graph n → β) (hx : ∀ p G, x (relabel p G) = x G)
    (G : Graph n) (hG : 2*G.card ≤ m) : ∃ H : Graph m,
      H.card = G.card ∧ x G = x (H.map (edgeEmb (Fin.castLEEmb hmn))) := by
  obtain ⟨H,p,hH,heq⟩ := graph_small_relabel hmn G hG
  refine ⟨H,hH,?_⟩
  rw [←heq,hx]

end Chouinard
