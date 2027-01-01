module
public import problems.chouinard_graphical_balanced.lean.Graph
public import Mathlib.Data.Finset.BooleanAlgebra
@[expose] public section
namespace Chouinard
open Finset

def edgePerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun e := ⟨e.val.map p.toEmbedding, by simp [e.property]⟩
  invFun e := ⟨e.val.map p.symm.toEmbedding, by simp [e.property]⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    simp
  right_inv e := by
    apply Subtype.ext
    ext x
    simp

theorem relabel_eq_map {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    relabel p G = G.map (edgePerm p).toEmbedding := by
  ext e
  simp only [relabel,mem_image,mem_map]
  rfl

theorem map_clique {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (cliqueEdges S).map (edgePerm p).toEmbedding = cliqueEdges (S.map p.toEmbedding) := by
  ext e
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hm
    apply mem_cliqueEdges.mpr
    change x.val.map p.toEmbedding ⊆ S.map p.toEmbedding
    exact map_subset_map.mpr (mem_cliqueEdges.mp hx)
  · intro hm
    let x := (edgePerm p).symm e
    have hx : edgePerm p x = e := Equiv.apply_symm_apply _ _
    refine mem_map.mpr ⟨x,?_ ,hx⟩
    apply mem_cliqueEdges.mpr
    apply (map_subset_map (f:=p.toEmbedding)).mp
    have hxe : x.val.map p.toEmbedding = e.val := congrArg Subtype.val hx
    rw [hxe]
    exact mem_cliqueEdges.mp hm

theorem hasK4_map_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    hasK4 (G.map (edgePerm p).toEmbedding) ↔ hasK4 G := by
  constructor
  · rintro ⟨T,hT,h⟩
    let S := T.map p.symm.toEmbedding
    have hS : S.map p.toEmbedding = T := by
      ext x
      simp [S]
    refine ⟨S,by simp [S,hT],?_⟩
    apply (map_subset_map (f:=(edgePerm p).toEmbedding)).mp
    rw [map_clique,hS]
    exact h
  · rintro ⟨S,hS,h⟩
    refine ⟨S.map p.toEmbedding,by simp [hS],?_⟩
    rw [← map_clique]
    exact map_subset_map.mpr h

theorem map_complement {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    (Gᶜ).map (edgePerm p).toEmbedding = (G.map (edgePerm p).toEmbedding)ᶜ := by
  -- Complement is univ minus the graph.
  rw [compl_eq_univ_sdiff, Finset.map_sdiff,map_univ_equiv,←compl_eq_univ_sdiff]

end Chouinard
