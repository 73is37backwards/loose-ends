module
public import problems.erdos_renyi_sos_diameter_four.lean.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
@[expose] public section

namespace ERSDiameterFour

open SimpleGraph Finset
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Every leaf parent adjacent to a hub reaches a point at distance three
from that hub without passing through the hub. -/
theorem hub_parent_avoiding
    (hd : ∀ u v, ∃ p : G.Walk u v, p.length ≤ 4)
    {h z s l : V} (hz : 3 ≤ G.dist h z) (hhs : G.Adj h s)
    (hsl : G.Adj s l) (hl : G.degree l = 1) :
    ∃ p : G.Walk s z, p.length ≤ 3 ∧ h ∉ p.support := by
  have hlz : l ≠ z := by
    intro he
    subst z
    have hh := dist_le (Walk.cons hhs (Walk.cons hsl Walk.nil))
    simp at hh
    omega
  obtain ⟨p,hp⟩ := hd l z
  cases p with
  | nil => exact (hlz rfl).elim
  | @cons _ m _ hlm p =>
    obtain ⟨t,_,ht⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    have hms : m = s := (ht m hlm).trans (ht s hsl.symm).symm
    subst m
    have hp3 : p.length ≤ 3 := by simp at hp; omega
    refine ⟨p,hp3,?_⟩
    intro hmem
    obtain ⟨q,r,hqr⟩ := Walk.mem_support_iff_exists_append.mp hmem
    have hq : 0 < q.length := by
      apply Nat.pos_of_ne_zero
      intro hq
      exact hhs.ne (Walk.eq_of_length_eq_zero hq).symm
    have hr := dist_le r
    rw [hqr, Walk.length_append] at hp3
    omega

/-- If all of the chosen neighbors of a hub can reach a common vertex along
walks that avoid the hub, deleting all but one of the chosen hub edges
preserves connectivity. Hence their number is at most the cycle rank plus one. -/
theorem connected_hub_surplus
    (hc : G.Connected) {h z : V} (S : Finset V)
    (hs : ∀ s ∈ S, G.Adj h s ∧ ∃ p : G.Walk s z, h ∉ p.support) :
    S.card ≤ excess G + 1 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨s₀,hs₀⟩ := hS
    let D : Finset (Sym2 V) := (S.erase s₀).map (Sym2.mkEmbedding h)
    let K : SimpleGraph V := G.deleteEdges (↑D : Set (Sym2 V))
    have hDcard : D.card = S.card - 1 := by
      change ((S.erase s₀).map (Sym2.mkEmbedding h)).card = _
      rw [Finset.card_map, Finset.card_erase_of_mem hs₀]
    have hDsub : D ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨s,hs',he⟩ := Finset.mem_map.mp he
      have ha := (hs s (Finset.mem_of_mem_erase hs')).1
      subst e
      exact mem_edgeFinset.mpr (by simpa using ha)
    have hreach (s : V) (hs' : s ∈ S) : K.Reachable s z := by
      obtain ⟨p,hp⟩ := (hs s hs').2
      refine ⟨p.toDeleteEdges _ ?_⟩
      intro e he hed
      obtain ⟨t,_,ht⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hed)
      subst e
      exact hp (p.fst_mem_support_of_mem_edges he)
    have hkeep : K.Adj h s₀ := by
      apply deleteEdges_adj.mpr
      refine ⟨(hs s₀ hs₀).1,?_⟩
      intro hm
      obtain ⟨s,hs',he⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hm)
      have hEq : s = s₀ := (Sym2.mkEmbedding h).injective he
      exact (Finset.mem_erase.mp hs').1 hEq
    have hhub (s : V) (hs' : s ∈ S) : K.Reachable h s :=
      hkeep.reachable.trans ((hreach s₀ hs₀).trans (hreach s hs').symm)
    have hadj {u v : V} (huv : G.Adj u v) : K.Reachable u v := by
      by_cases he : s(u,v) ∈ D
      · obtain ⟨s,hs',he'⟩ := Finset.mem_map.mp he
        have hr := hhub s (Finset.mem_of_mem_erase hs')
        change s(h,s) = s(u,v) at he'
        rw [Sym2.eq_iff] at he'
        rcases he' with ⟨heh,hes⟩ | ⟨heh,hes⟩
        · simpa [← heh, ← hes] using hr
        · simpa [← heh, ← hes] using hr.symm
      · exact (deleteEdges_adj.mpr ⟨huv,he⟩ : K.Adj u v).reachable
    have hk : K.Connected := by
      refine {preconnected := ?_, nonempty := ⟨h⟩}
      intro u v
      obtain ⟨p⟩ := hc u v
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | cons ha p ih => exact (hadj ha).trans ih
    have hkcount := hk.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at hkcount
    change Fintype.card V ≤ ecard K + 1 at hkcount
    have hKcard : ecard K = ecard G - D.card := by
      rw [ecard_eq_card_edgeFinset, ecard_eq_card_edgeFinset]
      change (G.deleteEdges (D : Set (Sym2 V))).edgeFinset.card = _
      rw [edgeFinset_deleteEdges, card_sdiff_of_subset hDsub]
    have hDle : D.card ≤ ecard G := by
      rw [ecard_eq_card_edgeFinset]
      exact card_le_card hDsub
    rw [hKcard,hDcard] at hkcount
    unfold excess
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Large common hubs force at least one fewer surplus edges than the number
of their chosen leaf-bearing neighbors. -/
theorem far_hub_surplus {k : ℕ} (hG : Admissible k G)
    {h z : V} (hz : 3 ≤ G.dist h z) (S : Finset V)
    (hs : ∀ s ∈ S, G.Adj h s ∧ ∃ l, G.Adj s l ∧ G.degree l = 1) :
    S.card ≤ excess G + 1 := by
  apply connected_hub_surplus G (admissible_connected hG) S
  intro s hs'
  obtain ⟨hhs,l,hsl,hl⟩ := hs s hs'
  obtain ⟨p,_,hp⟩ := hub_parent_avoiding G hG.2.2.2 hz hhs hsl hl
  exact ⟨hhs,p,hp⟩

end ERSDiameterFour
