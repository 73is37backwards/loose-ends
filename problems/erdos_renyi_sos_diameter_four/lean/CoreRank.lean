module
public import problems.erdos_renyi_sos_diameter_four.lean.CoreBasic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Set
@[expose] public section

namespace ERSDiameterFour

open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def leafVertices : Set V := (coreVertices G)ᶜ

instance leafVerticesDecidablePred : DecidablePred (· ∈ leafVertices G) :=
  fun v=>inferInstanceAs (Decidable (¬ 2≤G.degree v))

instance leafVerticesFintype : Fintype (leafVertices G) :=
  Fintype.ofFinset (univ.filter fun v => ¬ 2 ≤ G.degree v)
    (by simp [leafVertices, coreVertices])

omit [DecidableEq V] in
theorem leaf_degree_one {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (l : leafVertices G) : G.degree l = 1 := by
  have hp := degree_pos G hG hk (l : V)
  have hn : ¬ 2 ≤ G.degree l := l.property
  omega

omit [DecidableEq V] in
lemma vertex_card_split : Fintype.card (coreVertices G) +
    Fintype.card (leafVertices G) = Fintype.card V := by
  classical
  let e : (coreVertices G) ⊕ (leafVertices G) ≃ V := Equiv.Set.sumCompl (coreVertices G)
  simpa only [Fintype.card_sum] using Fintype.card_congr e

lemma exists_core_neighbor {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (l : leafVertices G) : ∃ v : coreVertices G, G.Adj l v := by
  have hl := leaf_degree_one G hG hk l
  have hpos : 0 < (G.neighborFinset (l : V)).card := by simp [hl]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have ha := (G.mem_neighborFinset _ _).mp hv
  exact ⟨⟨v,leaf_neighbor_core G hG hk hl ha⟩,ha⟩

noncomputable def leafParent {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (l : leafVertices G) : coreVertices G :=
  Classical.choose (exists_core_neighbor G hG hk l)

lemma leafParent_adj {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (l : leafVertices G) : G.Adj l (leafParent G hG hk l) :=
  Classical.choose_spec (exists_core_neighbor G hG hk l)

lemma leafParent_mem {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (l : leafVertices G) : leafParent G hG hk l ∈ leafParents G :=
  (mem_leafParents G).mpr ⟨l,(leafParent_adj G hG hk l).symm,leaf_degree_one G hG hk l⟩

noncomputable def leafFiber {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (v : coreVertices G) : Finset (leafVertices G) :=
  univ.filter fun l => leafParent G hG hk l = v

lemma leafFiber_card_eq_filter {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (v : coreVertices G) :
    (leafFiber G hG hk v).card =
      ((G.neighborFinset (v : V)).filter fun l => l ∉ coreVertices G).card := by
  classical
  let emb : leafVertices G ↪ V := Function.Embedding.subtype (· ∈ leafVertices G)
  have he : (leafFiber G hG hk v).map emb =
      (G.neighborFinset (v : V)).filter (fun l => l ∉ coreVertices G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,hl,hx⟩ := Finset.mem_map.mp hx
      have hp : leafParent G hG hk l = v := (mem_filter.mp hl).2
      have hax : G.Adj (v : V) (l : V) := by
        have ha := (leafParent_adj G hG hk l).symm
        rw [hp] at ha
        exact ha
      change (l : V) = x at hx
      subst x
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hax,l.property⟩
    · intro hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      let l : leafVertices G := ⟨x,hn⟩
      have ha : G.Adj (l : V) (v : V) := ((G.mem_neighborFinset _ _).mp hx).symm
      have hu : (leafParent G hG hk l : V) = (v : V) :=
        leaf_unique G (by have := leaf_degree_one G hG hk l; omega) (leafParent_adj G hG hk l) ha
      exact Finset.mem_map.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,Subtype.ext hu⟩,rfl⟩
  rw [← he,card_map]

omit [DecidableEq V] in
lemma core_neighbor_card_eq_filter (v : coreVertices G) :
    (coreGraph G).degree v =
      ((G.neighborFinset (v : V)).filter fun x => x ∈ coreVertices G).card := by
  classical
  have he : ((coreGraph G).neighborFinset v).map
      (Function.Embedding.subtype (· ∈ coreVertices G)) =
      (G.neighborFinset (v : V)).filter (· ∈ coreVertices G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mem_map.mp hx
      change (y:V)=x at hyx
      subst x
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((coreGraph G).mem_neighborFinset _ _).mp hy),y.property⟩
    · intro hx
      obtain ⟨ha,hc⟩ := mem_filter.mp hx
      let y : coreVertices G := ⟨x,hc⟩
      exact mem_map.mpr ⟨y,((coreGraph G).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp ha),rfl⟩
  rw [← he,card_map,card_neighborFinset_eq_degree]

theorem core_degree_split {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k)
    (v : coreVertices G) :
    G.degree v = (coreGraph G).degree v + (leafFiber G hG hk v).card := by
  classical
  have h := (G.neighborFinset (v : V)).card_filter_add_card_filter_not
    (fun x => x ∈ coreVertices G)
  rw [← core_neighbor_card_eq_filter G v, ← leafFiber_card_eq_filter G hG hk v,
    card_neighborFinset_eq_degree] at h
  exact h.symm

lemma leaf_card_sum {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k) :
    Fintype.card (leafVertices G) =
      ∑ v : coreVertices G, (leafFiber G hG hk v).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := leafParent G hG hk) (s := (univ : Finset (leafVertices G)))
    (t := (univ : Finset (coreVertices G))) (by intro _ _; simp)
  simpa [leafFiber] using h

lemma leaf_card_sum_parents {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k) :
    Fintype.card (leafVertices G) =
      ∑ v ∈ leafParents G, (leafFiber G hG hk v).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := leafParent G hG hk) (s := (univ : Finset (leafVertices G)))
    (t := leafParents G) (by
      intro l hl
      exact leafParent_mem G hG hk l)
  simpa [leafFiber] using h

/-- Each removed leaf removes exactly one unordered edge. -/
theorem core_edge_count {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k) :
    ecard G = ecard (coreGraph G) + Fintype.card (leafVertices G) := by
  classical
  let e : (coreVertices G) ⊕ (leafVertices G) ≃ V := Equiv.Set.sumCompl (coreVertices G)
  have hpart : (∑ v : coreVertices G, G.degree v) +
      (∑ l : leafVertices G, G.degree l) = ∑ v : V, G.degree v := by
    have hh := Fintype.sum_equiv e (fun x => G.degree (e x)) (fun v => G.degree v) (fun _=>rfl)
    rw [Fintype.sum_sum_type] at hh
    exact hh
  have hC : (∑ v : coreVertices G, G.degree v) =
      (∑ v : coreVertices G, (coreGraph G).degree v) + Fintype.card (leafVertices G) := by
    simp_rw [core_degree_split G hG hk]
    rw [Finset.sum_add_distrib, ← leaf_card_sum G hG hk]
  have hL : (∑ l : leafVertices G, G.degree l) = Fintype.card (leafVertices G) := by
    simp_rw [leaf_degree_one G hG hk]
    simp
  rw [hC,hL,(coreGraph G).sum_degrees_eq_twice_card_edges,
    G.sum_degrees_eq_twice_card_edges, ← ecard_eq_card_edgeFinset (coreGraph G),
    ← ecard_eq_card_edgeFinset G] at hpart
  omega

/-- The nonnegative cyclomatic number is unchanged when all degree-one leaves are removed. -/
theorem core_rank {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k) :
    ecard (coreGraph G) + 1 = Fintype.card (coreVertices G) + excess G := by
  have hm : 2 * Fintype.card (coreVertices G) ≤
      ∑ v : coreVertices G, (coreGraph G).degree v := by
    calc
      _ = ∑ _ : coreVertices G, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun v _ => core_min_degree G hG hk v)
  rw [(coreGraph G).sum_degrees_eq_twice_card_edges,
    ← ecard_eq_card_edgeFinset (coreGraph G)] at hm
  have he := core_edge_count G hG hk
  have hv := vertex_card_split G
  unfold excess
  omega

/-- At least two neighbors of each core vertex are also in the core. -/
theorem core_card_bound {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k) :
    Fintype.card V ≤ Fintype.card (coreVertices G) * (k - 1) := by
  have hb (v : coreVertices G) : (leafFiber G hG hk v).card ≤ k - 2 := by
    have hsplit := core_degree_split G hG hk v
    have hc := core_min_degree G hG hk v
    have hdeg := hG.2.1 (v : V)
    omega
  have hL : Fintype.card (leafVertices G) ≤ Fintype.card (coreVertices G) * (k - 2) := by
    rw [leaf_card_sum G hG hk]
    calc
      _ ≤ ∑ _ : coreVertices G, (k - 2) := Finset.sum_le_sum (fun v _ => hb v)
      _ = _ := by simp
  have hv := vertex_card_split G
  have he : 1 + (k - 2) = k - 1 := by omega
  calc
    Fintype.card V = Fintype.card (coreVertices G) + Fintype.card (leafVertices G) := hv.symm
    _ ≤ Fintype.card (coreVertices G) + Fintype.card (coreVertices G) * (k - 2) :=
      Nat.add_le_add_left hL _
    _ = _ := by rw [← he,Nat.mul_add,Nat.mul_one]

/-- Every removed leaf has a parent in the parent set, with at most k leaves per parent. -/
theorem leaf_parent_bound {k : ℕ} (hG : Admissible k G) (hk : 60 ≤ k) :
    Fintype.card V ≤ Fintype.card (coreVertices G) + k * (leafParents G).card := by
  have hb (v : coreVertices G) : (leafFiber G hG hk v).card ≤ k := by
    have hsplit := core_degree_split G hG hk v
    have hd := hG.2.1 (v : V)
    omega
  have hL : Fintype.card (leafVertices G) ≤ k * (leafParents G).card := by
    rw [leaf_card_sum_parents G hG hk]
    calc
      _ ≤ ∑ _ ∈ leafParents G, k := Finset.sum_le_sum (fun v _ => hb v)
      _ = _ := by simp [Nat.mul_comm]
  have hv := vertex_card_split G
  omega

end
end ERSDiameterFour
