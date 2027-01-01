module
public import problems.chouinard_graphical_balanced.lean.OrbitBound
public import Mathlib.GroupTheory.Perm.Fin
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

def pairEmb {n q : ℕ} (h : 2*q≤n) : Fin q × Fin 2 ↪ Fin n where
  toFun x := ⟨2*x.1.val+x.2.val,by have := x.1.isLt; have := x.2.isLt; omega⟩
  inj' := by
    intro x y he
    have hh := congrArg Fin.val he
    change 2*x.1.val+x.2.val = 2*y.1.val+y.2.val at hh
    have hx := x.2.isLt
    have hy := y.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def pairEdge {n q : ℕ} (e : Fin q × Fin 2 ↪ Fin n) : Fin q ↪ Edge n where
  toFun i := ⟨{e (i,0),e (i,1)},by
    have hne : e (i,0)≠e (i,1) := by
      intro he
      have hh := congrArg Prod.snd (e.injective he)
      exact (by decide : (0:Fin 2)≠1) hh
    simp [hne]⟩
  inj' := by
    intro i j hh
    have hh' := congrArg Subtype.val hh
    change ({e (i,0),e (i,1)} : Finset (Fin n)) = {e (j,0),e (j,1)} at hh'
    have hm : e (i,0) ∈ ({e (j,0),e (j,1)} : Finset (Fin n)) := by rw [←hh']; simp
    rcases (show e (i,0)=e (j,0) ∨ e (i,0)=e (j,1) by simpa using hm) with h|h
    · exact congrArg Prod.fst (e.injective h)
    · exact congrArg Prod.fst (e.injective h)

noncomputable def pairPerm {n q : ℕ} (e : Fin q × Fin 2 ↪ Fin n)
    (p : Equiv.Perm (Fin q)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.extendDomain (Equiv.prodCongr p (Equiv.refl (Fin 2))) e.toEquivRange

theorem pairPerm_apply {n q : ℕ} (e : Fin q × Fin 2 ↪ Fin n) (p : Equiv.Perm (Fin q))
    (i : Fin q) (j : Fin 2) : pairPerm e p (e (i,j)) = e (p i,j) := by
  unfold pairPerm
  simpa using Equiv.Perm.extendDomain_apply_subtype (Equiv.prodCongr p (Equiv.refl (Fin 2))) e.toEquivRange (Set.mem_range_self (i,j))

theorem edgePerm_pair {n q : ℕ} (e : Fin q × Fin 2 ↪ Fin n) (p : Equiv.Perm (Fin q))
    (i : Fin q) : edgePerm (pairPerm e p) (pairEdge e i) = pairEdge e (p i) := by
  apply Subtype.ext
  change ({e (i,0),e (i,1)} : Finset (Fin n)).map (pairPerm e p).toEmbedding =
    {e (p i,0),e (p i,1)}
  simp [pairPerm_apply]

theorem matching_invariant {n q : ℕ} (e : Fin q × Fin 2 ↪ Fin n) (p : Equiv.Perm (Fin q)) :
    relabel (pairPerm e p) (univ.map (pairEdge e)) = univ.map (pairEdge e) := by
  rw [relabel_eq_map,map_map]
  have he : (pairEdge e).trans (edgePerm (pairPerm e p)).toEmbedding =
      p.toEmbedding.trans (pairEdge e) := by
    apply Function.Embedding.ext
    intro i
    exact edgePerm_pair e p i
  rw [he,←map_map,map_univ_equiv]

theorem matching_complement_bound {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hlam : 0 < lam)
    (hq : t+q=n.choose 2) (hn : 2*q≤n) : q≤lam := by
  classical
  let e := pairEmb hn
  let R : Graph n := univ.map (pairEdge e)
  let T : Graph n := Rᶜ
  have hR : R.card=q := by simp [R]
  have hT : T.card=t := by rw [show T=Rᶜ from rfl,card_compl,card_edge,hR]; omega
  have hnum := des.strength T hT
  have hnemp : (D.filter (T⊆·)).Nonempty := card_pos.mp (by omega)
  obtain ⟨B,hBm⟩ := hnemp
  obtain ⟨hB,hTB⟩ := mem_filter.mp hBm
  have hb := des.blockSize B hB
  have hC : Bᶜ.card = n.choose 2-B.card := by rw [card_compl,card_edge]
  have hsub : Bᶜ ⊆ R := by simpa [T] using compl_subset_compl.mpr hTB
  have hc : Bᶜ.Nonempty := card_pos.mp (by omega)
  obtain ⟨f,hf⟩ := hc
  obtain ⟨u,_,hu⟩ := mem_map.mp (hsub hf)
  have he : R.card>Bᶜ.card := by rw [hR,hC]; omega
  obtain ⟨g,hg⟩ := exists_mem_notMem_of_card_lt_card he
  obtain ⟨w,_,hw⟩ := mem_map.mp hg.1
  let P (i : Fin q) := pairEdge e i ∈ Bᶜ
  have hPu : P u := by change pairEdge e u ∈ Bᶜ; rwa [hu]
  have hPw : ¬ P w := by change pairEdge e w ∉ Bᶜ; rw [hw]; exact hg.2
  let p (x : Fin q) := localPerm P u w x
  let F (x : Fin q) := relabel (pairPerm e (p x)) B
  have maps : Set.MapsTo F (↑(univ : Finset (Fin q))) (↑(D.filter (T⊆·))) := by
    intro x _
    apply mem_filter.mpr
    refine ⟨(des.invariant _ B).mpr hB,?_⟩
    change T ⊆ relabel (pairPerm e (p x)) B
    rw [relabel_eq_map]
    have hr := matching_invariant e (p x)
    rw [relabel_eq_map] at hr
    have heq : T.map (edgePerm (pairPerm e (p x))).toEmbedding=T := by
      change Rᶜ.map (edgePerm (pairPerm e (p x))).toEmbedding=Rᶜ
      rw [map_complement,hr]
    rw [←heq]
    exact map_subset_map.mpr hTB
  have inj : (↑(univ : Finset (Fin q)) : Set (Fin q)).InjOn F := by
    intro x _ y _ hxy
    apply localPerm_distinct P hPu hPw
    intro z
    have equiv (a : Fin q) : pairEdge e z ∈ (F a)ᶜ ↔ P (p a z) := by
      change pairEdge e z ∈ (relabel (pairPerm e (p a)) B)ᶜ ↔ pairEdge e (p a z) ∈ Bᶜ
      rw [relabel_eq_map,←map_complement]
      have heq : edgePerm (pairPerm e (p a)) (pairEdge e (p a z)) = pairEdge e z := by
        rw [edgePerm_pair]
        exact congrArg (pairEdge e) (localPerm_cancel P u w a z)
      rw [←heq]
      exact mem_map' _
    exact (equiv x).symm.trans (hxy ▸ equiv y)
  have hh := card_le_card_of_injOn F maps inj
  simpa [hnum] using hh

end Chouinard
