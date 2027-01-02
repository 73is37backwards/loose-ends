module
public import problems.erdos_renyi_sos_sparse_diameter.lean.PairCount
public import problems.erdos_renyi_sos_sparse_diameter.lean.Good
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
@[expose] public section

namespace ERSGolden
open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Low endpoint pairs covered by a length-`p` walk entirely inside the high set,
with an extra edge to each low endpoint. -/
noncomputable def goodPairs (H : Finset V) (p : ℕ) : Finset (V × V) :=
  (Finset.univ : Finset {v : V // v∈H}).biUnion (fun x =>
    (reachSet (G.induce (↑H : Set V)) p x).biUnion (fun y =>
      (G.neighborFinset x.val \ H) ×ˢ (G.neighborFinset y.val \ H)))

theorem goodPairs_card_le (H : Finset V) (p : ℕ) :
    (goodPairs G H p).card ≤ goodWeight G H p := by
  unfold goodPairs goodWeight
  refine Finset.card_biUnion_le.trans ?_
  apply Finset.sum_le_sum
  intro x _
  refine Finset.card_biUnion_le.trans ?_
  simp [lowDegree]

theorem goodPairs_mem_of_walk {d : ℕ} (hd : 3≤d) {H : Finset V} {u v : V}
    (hu : u∉H) (hv : v∉H) (p : G.Walk u v) (hp : p.length=d)
    (hi : ∀ j : ℕ, 0<j → j<d → p.getVert j ∈ H) :
    (u,v) ∈ goodPairs G H (d-2) := by
  classical
  let q := (p.drop 1).take (d-2)
  have hql : q.length=d-2 := by
    simp [q,hp,min_eq_left (show d-2≤d-1 by omega)]
  have hq : ∀ w ∈ q.support, w∈(↑H : Set V) := by
    intro w hw
    obtain ⟨i,hiw,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    have hi' : i ≤ d-2 := by omega
    have hget : q.getVert i = p.getVert (1+i) := by
      simp [q, min_eq_right hi']
    rw [hget] at hiw
    rw [← hiw]
    exact hi (1+i) (by omega) (by omega)
  let x : {w : V // w∈H} := ⟨p.getVert 1,hq _ q.start_mem_support⟩
  let y : {w : V // w∈H} := ⟨(p.drop 1).getVert (d-2),hq _ q.end_mem_support⟩
  have hreach : y∈reachSet (G.induce (↑H : Set V)) (d-2) x := by
    apply mem_reachSet.mpr
    exact ⟨q.induce (↑H : Set V) hq, by rw [Walk.length_induce]; exact hql⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨x,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨y,hreach,?_⟩⟩
  rw [Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff]
  refine ⟨⟨(G.mem_neighborFinset _ _).mpr ?_,hu⟩,⟨(G.mem_neighborFinset _ _).mpr ?_,hv⟩⟩
  · have hh := p.adj_getVert_succ (i := 0) (by omega)
    simpa [x] using hh.symm
  · change G.Adj ((p.drop 1).getVert (d-2)) v
    rw [Walk.drop_getVert, show 1+(d-2)=d-1 by omega]
    have hp' := p.adj_getVert_succ (i := d-1) (by omega)
    rwa [show d-1+1=p.length by omega, Walk.getVert_length] at hp'

/-- Union of all exceptional pair sets, shorter paths and paths with a low internal vertex. -/
noncomputable def coverPairs (d T : ℕ) : Finset (V × V) :=
  let H := highSet G T
  shortPairs G 0 ∪ (H ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ H) ∪
    ((Finset.range (d-1)).biUnion (fun j => shortPairs G (j+1))) ∪
    ((Finset.range (d-1)).biUnion (fun j => badPairs G d T (j+1))) ∪
    goodPairs G H (d-2)

theorem coverPairs_univ {d T : ℕ} (hd : 3≤d) (hD : diameterBound G d) :
    coverPairs G d T = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  rintro ⟨u,v⟩
  by_cases huv : u=v
  · subst v
    simp only [coverPairs, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((mem_shortPairs G).mpr ⟨Walk.nil,rfl⟩)))))
  by_cases hu : u∈highSet G T
  · simp [coverPairs,hu]
  by_cases hv : v∈highSet G T
  · simp [coverPairs,hv]
  obtain ⟨p,hp⟩ := hD u v
  have hp0 : 0<p.length := by
    by_contra! h
    exact huv (Walk.eq_of_length_eq_zero (p := p) (by omega))
  by_cases hshort : p.length<d
  · have hm : (u,v) ∈ (Finset.range (d-1)).biUnion (fun j => shortPairs G (j+1)) := by
      apply Finset.mem_biUnion.mpr
      refine ⟨p.length-1,Finset.mem_range.mpr (by omega),(mem_shortPairs G).mpr ⟨p,by omega⟩⟩
    simp [coverPairs,hm]
  have hpd : p.length=d := by omega
  by_cases hlow : ∃ j : ℕ, 0<j ∧ j<d ∧ G.degree (p.getVert j)≤T
  · obtain ⟨j,hj,hjd,hjlo⟩ := hlow
    have hm : (u,v) ∈ (Finset.range (d-1)).biUnion (fun j => badPairs G d T (j+1)) := by
      apply Finset.mem_biUnion.mpr
      refine ⟨j-1,Finset.mem_range.mpr (by omega),?_⟩
      rw [show j-1+1=j by omega]
      exact badPairs_mem_of_walk G p hpd (by omega) hjlo
    simp [coverPairs,hm]
  · have hi : ∀ j : ℕ, 0<j → j<d → p.getVert j∈highSet G T := by
      intro j hj hjd
      simp only [highSet,Finset.mem_filter,Finset.mem_univ,true_and]
      by_contra! hn
      exact hlow ⟨j,hj,hjd,hn⟩
    have hm := goodPairs_mem_of_walk G hd hu hv p hpd hi
    simp [coverPairs,hm]

end ERSGolden
