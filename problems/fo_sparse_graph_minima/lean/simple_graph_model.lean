module

public import problems.fo_sparse_graph_minima.lean.saturation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin

/-! Real simple graphs represented by the finite component model. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace FiniteFO

open SparseProfiles

/-- The number of unordered edges, independent of any chosen finite enumeration. -/
def edgeCount {V : Type*} (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

theorem edgeCount_eq_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := by
  rw [edgeCount, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

def ConnectedGraph.toSimpleGraph (G : ConnectedGraph) : SimpleGraph (Fin G.size) where
  Adj i j := G.adj i j = true
  symm := ⟨fun i j h => (G.symm j i).trans h⟩
  loopless := ⟨fun i => by simp [G.loopless i]⟩

/-- An actual connected simple graph on a labelled nonempty finite vertex set. -/
def ConnectedGraph.ofSimpleGraph {n : ℕ} (H : SimpleGraph (Fin n)) (hc : H.Connected) : ConnectedGraph := by
  classical
  refine ⟨n, ?_, fun i j => decide (H.Adj i j), ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr hc.nonempty |>.trans_le (by simp)
  · intro i j
    by_cases h : H.Adj i j
    · simp [h, h.symm]
    · have h' : ¬ H.Adj j i := fun hh => h hh.symm
      simp [h,h']
  · intro i; simp
  · intro S hS hS'
    by_contra hn
    have closed : ∀ x y, x ∈ S → H.Adj x y → y ∈ S := by
      intro x y hx hxy
      by_contra hy
      exact hn ⟨x,hx,y,hy,decide_eq_true hxy⟩
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy⟩ : ∃ y : Fin n, y ∉ S := by
      by_contra h
      push Not at h
      exact hS' (Finset.eq_univ_of_forall h)
    obtain ⟨p⟩ := hc.preconnected x y
    have preserve {a b : Fin n} (w : H.Walk a b) : a ∈ S → b ∈ S := by
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (closed _ _ ha h)
    exact hy (preserve p hx)

@[simp] theorem ofSimpleGraph_adj {n : ℕ} (H : SimpleGraph (Fin n)) (hc : H.Connected)
    (x y : Fin n) : (ConnectedGraph.ofSimpleGraph H hc).adj x y = true ↔ H.Adj x y := by
  classical
  change decide (H.Adj x y) = true ↔ H.Adj x y
  simp

theorem ofSimpleGraph_size {n : ℕ} (H : SimpleGraph (Fin n)) (hc : H.Connected) :
    (ConnectedGraph.ofSimpleGraph H hc).size = n := rfl

/-- The model's ordered representatives count each actual unordered edge once. -/
theorem component_edges_eq_edgeCount (C : ConnectedGraph) :
    C.edges = edgeCount C.toSimpleGraph := by
  classical
  rw [edgeCount_eq_edgeFinset]
  unfold ConnectedGraph.edges inside
  refine Finset.card_bij (fun p _ => s(p.1,p.2)) ?_ ?_ ?_
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2.2.2
  · intro p hp q hq h
    rcases (Sym2.mk_eq_mk_iff.mp h) with h' | h'
    · exact h'
    · have hp' := (Finset.mem_filter.mp hp).2.2.2.1
      have hq' := (Finset.mem_filter.mp hq).2.2.2.1
      rw [h'] at hp'
      exact (lt_asymm hp' hq').elim
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : C.toSimpleGraph.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,hlt,hab⟩,rfl⟩
      · exact ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,hgt,hab.symm⟩,Sym2.eq_swap⟩

/-- The component-union relation is the adjacency of a genuine simple graph. -/
def unionGraph (L : List ConnectedGraph) : SimpleGraph (UnionVertex L) where
  Adj := UnionAdj L
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hij : i = j := h.choose
    subst j
    exact (union_same i y x).mpr ((L.get i).symm y x |>.trans ((union_same i x y).mp h))⟩
  loopless := ⟨by
    rintro ⟨i,x⟩ h
    have h' := (union_same i x x).mp h
    exact Bool.false_ne_true (((L.get i).loopless x).symm.trans h')⟩

theorem vCount_eq_sum_get {α : Type*} (v : α → ℕ) (L : List α) :
    vCount v L = ∑ i : Fin L.length, v (L.get i) := by
  unfold vCount
  rw [← List.sum_ofFn]
  change (L.map v).sum = (List.ofFn (v ∘ L.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem union_vertex_count (L : List ConnectedGraph) :
    Fintype.card (UnionVertex L) = vCount ConnectedGraph.size L := by
  simp [UnionVertex, vCount_eq_sum_get]

/-- An oriented edge of a union has both endpoints in exactly one component. -/
def unionDartEquiv (L : List ConnectedGraph) :
    (unionGraph L).Dart ≃ Σ i : Fin L.length, (L.get i).toSimpleGraph.Dart where
  toFun d := by
    rcases d with ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,hadj⟩
    have hij : i = j := hadj.choose
    subst j
    exact ⟨i,⟨(x,y),(union_same i x y).mp hadj⟩⟩
  invFun d := ⟨(⟨d.1,d.2.fst⟩,⟨d.1,d.2.snd⟩),(union_same d.1 d.2.fst d.2.snd).mpr d.2.adj⟩
  left_inv := by
    rintro ⟨⟨⟨i,x⟩,⟨j,y⟩⟩,hadj⟩
    have hij : i = j := hadj.choose
    subst j
    rfl
  right_inv := by
    rintro ⟨i,⟨⟨x,y⟩,hadj⟩⟩
    rfl

theorem union_edge_count (L : List ConnectedGraph) :
    edgeCount (unionGraph L) = vCount ConnectedGraph.edges L := by
  classical
  have h := Fintype.card_congr (unionDartEquiv L)
  rw [Fintype.card_sigma, SimpleGraph.dart_card_eq_twice_card_edges] at h
  simp_rw [SimpleGraph.dart_card_eq_twice_card_edges] at h
  have hm (i : Fin L.length) : (L.get i).toSimpleGraph.edgeFinset.card = (L.get i).edges :=
    (edgeCount_eq_edgeFinset _).symm.trans (component_edges_eq_edgeCount _).symm
  simp_rw [hm, ← Finset.mul_sum] at h
  rw [edgeCount_eq_edgeFinset, vCount_eq_sum_get]
  omega

end FiniteFO
