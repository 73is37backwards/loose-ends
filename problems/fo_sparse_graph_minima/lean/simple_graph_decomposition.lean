module

public import problems.fo_sparse_graph_minima.lean.simple_graph_model

/-! Decompose every finite simple graph, and preserve the literal first-order semantics. -/

@[expose] public section

noncomputable section

namespace FiniteFO

open SparseProfiles

private theorem cast_component_adj {C D : ConnectedGraph} (h : C = D) (x y : Fin C.size) :
    C.adj x y = true ↔ D.adj (finCongr (congrArg ConnectedGraph.size h) x)
      (finCongr (congrArg ConnectedGraph.size h) y) = true := by
  subst D
  rfl

/-- Every labelled finite simple graph is isomorphic to a union of genuine connected components. -/
theorem exists_component_decomposition {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ L : List ConnectedGraph, Nonempty (unionGraph L ≃g G) := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let compIndex := (Fintype.equivFin G.ConnectedComponent).symm
  let label (c : G.ConnectedComponent) := (Fintype.equivFin (↑c : Type)).symm
  let localGraph (c : G.ConnectedComponent) := c.toSimpleGraph.comap (label c)
  have localConnected (c : G.ConnectedComponent) : (localGraph c).Connected :=
    (SimpleGraph.Iso.comap (label c) c.toSimpleGraph).connected_iff.mpr c.connected_toSimpleGraph
  let comp (c : G.ConnectedComponent) := ConnectedGraph.ofSimpleGraph (localGraph c) (localConnected c)
  let L : List ConnectedGraph := List.ofFn (fun j => comp (compIndex j))
  let index : Fin L.length ≃ G.ConnectedComponent :=
    (finCongr (by simp [L])).trans compIndex
  have hget (i : Fin L.length) : L.get i = comp (index i) := by
    change (List.ofFn (fun j => comp (compIndex j))).get i = comp (compIndex (Fin.cast (by simp [L]) i))
    exact List.get_ofFn _ i
  let localEquiv (i : Fin L.length) : Fin (L.get i).size ≃ index i :=
    (finCongr (congrArg ConnectedGraph.size (hget i))).trans (label (index i))
  have hlocal (i : Fin L.length) (x y : Fin (L.get i).size) :
      (L.get i).adj x y = true ↔ G.Adj (localEquiv i x).val (localEquiv i y).val := by
    refine (cast_component_adj (hget i) x y).trans ?_
    exact ofSimpleGraph_adj (localGraph (index i)) (localConnected (index i)) _ _
  let f : UnionVertex L ≃ Fin n :=
    (Equiv.sigmaCongr index localEquiv).trans G.verticesEquivSigmaConnectedComponent.symm
  have f_apply (i : Fin L.length) (x : Fin (L.get i).size) :
      f ⟨i,x⟩ = (localEquiv i x).val := rfl
  refine ⟨L, ⟨⟨f, ?_⟩⟩⟩
  rintro ⟨i,x⟩ ⟨j,y⟩
  change G.Adj (f ⟨i,x⟩) (f ⟨j,y⟩) ↔ UnionAdj L ⟨i,x⟩ ⟨j,y⟩
  rw [f_apply,f_apply]
  by_cases hij : i = j
  · subst j
    exact (hlocal i x y).symm.trans (union_same i x y).symm
  · constructor
    · intro hadj
      have hc := SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hx : G.connectedComponentMk (localEquiv i x).val = index i := (localEquiv i x).property
      have hy : G.connectedComponentMk (localEquiv j y).val = index j := (localEquiv j y).property
      rw [hx,hy] at hc
      exact (hij (index.injective hc)).elim
    · rintro ⟨he,_⟩
      exact (hij he).elim

/-- Truth of a finite first-order formula is invariant under an adjacency-preserving equivalence. -/
theorem denotes_equiv {V W : Type*} (e : V ≃ W) (R : V → V → Prop) (S : W → W → Prop)
    (h : ∀ x y, R x y ↔ S (e x) (e y)) {k : ℕ} (F : Formula k) (a : Fin k → V) :
    Denotes R F a ↔ Denotes S F (e ∘ a) := by
  induction F with
  | equ i j => exact e.injective.eq_iff.symm
  | edge i j => exact h _ _
  | neg F ih => exact not_congr (ih a)
  | and F K ihF ihK => exact and_congr (ihF a) (ihK a)
  | ex F ih =>
    have he (v : V) : e ∘ Fin.cases v a = Fin.cases (e v) (e ∘ a) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    change (∃ v, Denotes R F (Fin.cases v a)) ↔ ∃ w, Denotes S F (Fin.cases w (e ∘ a))
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨e v, he v ▸ (ih _).mp hv⟩
    · rintro ⟨w,hw⟩
      refine ⟨e.symm w,(ih _).mpr ?_⟩
      rwa [he,e.apply_symm_apply]

theorem denotes_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (F : Formula 0) :
    Denotes G.Adj F EmptyAssignment ↔ Denotes H.Adj F EmptyAssignment := by
  have h := denotes_equiv e.toEquiv G.Adj H.Adj (fun _ _ => e.map_rel_iff.symm) F EmptyAssignment
  have he : e.toEquiv ∘ EmptyAssignment = (EmptyAssignment : Fin 0 → W) := by
    funext i; exact Fin.elim0 i
  rwa [he] at h

/-- Exact edge counts do not depend on vertex labels. -/
theorem edgeCount_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edgeCount G = edgeCount H := Nat.card_congr e.mapEdgeSet

/-- Decomposition preserves the order, number of unordered edges, and sentence truth. -/
theorem decompose_graph {n : ℕ} (G : SimpleGraph (Fin n)) (F : Formula 0) :
    ∃ L : List ConnectedGraph,
      vCount ConnectedGraph.size L = n ∧ vCount ConnectedGraph.edges L = edgeCount G ∧
      (Denotes (UnionAdj L) F EmptyAssignment ↔ Denotes G.Adj F EmptyAssignment) := by
  classical
  obtain ⟨L,⟨e⟩⟩ := exists_component_decomposition G
  refine ⟨L, ?_, ?_, denotes_iso e F⟩
  · rw [← union_vertex_count, Fintype.card_congr e.toEquiv, Fintype.card_fin]
  · rw [← union_edge_count, edgeCount_iso e]

/-- Every finite union of the prescribed order realizes a labelled simple graph of that order. -/
theorem realize_graph {L : List ConnectedGraph} {n : ℕ} (hn : vCount ConnectedGraph.size L = n)
    (F : Formula 0) :
    ∃ G : SimpleGraph (Fin n), edgeCount G = vCount ConnectedGraph.edges L ∧
      (Denotes G.Adj F EmptyAssignment ↔ Denotes (UnionAdj L) F EmptyAssignment) := by
  let e : UnionVertex L ≃ Fin n := Fintype.equivFinOfCardEq ((union_vertex_count L).trans hn)
  let G := (unionGraph L).map e
  let iso : unionGraph L ≃g G := SimpleGraph.Iso.map e _
  exact ⟨G, (edgeCount_iso iso).symm.trans (union_edge_count _), (denotes_iso iso F).symm⟩

end FiniteFO
