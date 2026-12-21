module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_foundation
public import problems.oriented_tournament_blowup_saturation.lean.missing_graph_bridge

/-! The missing-adjacency component bound with unequal class sizes. -/

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {w : Fin 3 → ℕ} {s t : ℕ}

theorem weighted_reach_in_part (D : WeightedCopy A triangleArc w) {i : Fin 3}
    {x y : {z : V // z ∉ D.carrierᶜ}}
    (path : ((missingGraph A).induce {z | z ∉ D.carrierᶜ}).Reachable x y)
    (hx : x.1 ∈ D.part i) : y.1 ∈ D.part i := by
  classical
  rw [SimpleGraph.reachable_eq_reflTransGen] at path
  induction path with
  | refl => exact hx
  | @tail x y r ed ih =>
    have hy : y.1 ∈ D.carrier := by simpa using y.property
    obtain ⟨j,hj⟩ := D.mem_carrier.mp hy
    have eq : i = j := by
      by_contra hn
      rcases triangleArc_complete i j hn with e | e
      · exact ed.2 (Or.inl ((D.cross i j hn _ ih _ hj).mpr e))
      · exact ed.2 (Or.inr ((D.cross j i (fun e => hn e.symm) _ hj _ ih).mpr e))
    exact eq.symm ▸ hj

theorem weighted_missing_after_delete (D : WeightedCopy A triangleArc w)
    (hw : ∀ i, w i ≤ s) {x : V} (hx : x ∉ D.carrierᶜ) :
    (AdmissibleCliqueCore.component (missingGraph A) D.carrierᶜ x).card ≤ s := by
  classical
  have hxD : x ∈ D.carrier := by simpa using hx
  obtain ⟨i,hi⟩ := D.mem_carrier.mp hxD
  have sub : AdmissibleCliqueCore.component (missingGraph A) D.carrierᶜ x ⊆ D.part i := by
    intro y hy
    change y ∈ Finset.univ.filter (fun y =>
      ∃ (hx : x ∉ D.carrierᶜ) (hy : y ∉ D.carrierᶜ),
        ((missingGraph A).induce {z | z ∉ D.carrierᶜ}).Reachable ⟨x,hx⟩ ⟨y,hy⟩) at hy
    obtain ⟨_,hx',hy',p⟩ := Finset.mem_filter.mp hy
    exact weighted_reach_in_part D p hi
  exact (Finset.card_le_card sub).trans ((D.size i).le.trans (hw i))

omit [Fintype V] in
theorem weighted_core_in_copy (h : WeightedTriangleCoreRules A w) (x : V) :
    ∃ C : WeightedCopy A triangleArc w, x ∈ C.carrier := by
  obtain ⟨b,hb⟩ := h.active x
  obtain ⟨D,hd⟩ := h.avoid b
  exact ⟨D,by by_contra hx; exact h.outside D x hx b hd hb⟩

theorem weighted_nonNbr_upper (h : WeightedTriangleCoreRules A w)
    (hw : ∀ i, w i ≤ s)
    (hsize : Fintype.card V = (∑ i, w i) + t) (x : V) :
    (nonNbr A x).card ≤ s+t := by
  classical
  obtain ⟨C,hx⟩ := weighted_core_in_copy h x
  obtain ⟨i,hxi⟩ := C.mem_carrier.mp hx
  have sub : C.carrier \ C.part i ⊆ (nonNbr A x)ᶜ := by
    intro y hy
    obtain ⟨hyC,hyi⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨j,hyj⟩ := C.mem_carrier.mp hyC
    have ne : i ≠ j := fun e => hyi (e.symm ▸ hyj)
    refine Finset.mem_compl.mpr (fun z => (mem_nonNbr.mp z) ?_)
    rcases triangleArc_complete i j ne with e | e
    · exact Or.inl ((C.cross i j ne _ hxi _ hyj).mpr e)
    · exact Or.inr ((C.cross j i ne.symm _ hyj _ hxi).mpr e)
  have hh := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (C.part_subset i),C.carrier_size,C.size,Finset.card_compl,hsize] at hh
  have hi : w i ≤ ∑ j, w j := calc
    w i = (C.part i).card := (C.size i).symm
    _ ≤ C.carrier.card := Finset.card_le_card (C.part_subset i)
    _ = _ := C.carrier_size
  have hn := Finset.card_le_univ (nonNbr A x)
  rw [hsize] at hn
  have upper := hw i
  omega

theorem weighted_missing_degree [DecidableRel (missingGraph A).Adj]
    (h : WeightedTriangleCoreRules A w) (hw : ∀ i, w i ≤ s) (hno : ∀ x, ¬ A x x)
    (hsize : Fintype.card V = (∑ i, w i) + t) (x : V) :
    (missingGraph A).degree x ≤ s+t-1 := by
  classical
  let G := missingGraph A
  have hn : x ∉ G.neighborFinset x := by simp
  have sub : insert x (G.neighborFinset x) ⊆ nonNbr A x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with e | e
    · subst z
      exact self_mem_nonNbr hno x
    · exact mem_nonNbr.mpr (((G.mem_neighborFinset x z).mp e).2)
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn,SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hi := weighted_nonNbr_upper h hw hsize x
  change G.degree x ≤ s+t-1
  omega

theorem weighted_missing_support_small (h : WeightedTriangleCoreRules A w)
    (hw : ∀ i, w i ≤ s) (hno : ∀ x, ¬ A x x) (hb : 2*s ≤ ∑ i, w i)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hsize : Fintype.card V = (∑ i, w i) + t)
    (C : (missingGraph A).ConnectedComponent) : C.supp.ncard ≤ s := by
  classical
  let admissible : Finset V → Prop := fun U => ∃ D : WeightedCopy A triangleArc w, U = D.carrierᶜ
  refine C.ind (fun x => ?_)
  rw [← AdmissibleCliqueCore.card_component_empty_eq_support (missingGraph A) x]
  have high : 2*s+t ≤ Fintype.card V := by omega
  refine AdmissibleCliqueCore.components_small_of_clique_covers
    (missingGraph A) hs ht high (weighted_missing_degree h hw hno hsize)
    admissible ?_ ?_ ?_ x
  · intro U hU
    obtain ⟨D,rfl⟩ := hU
    constructor
    · rw [Finset.card_compl,D.carrier_size,hsize]
      omega
    · intro a b ha hb ne
      exact ⟨ne,h.outside D a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)⟩
  · intro x
    obtain ⟨D,hD⟩ := h.avoid x
    exact ⟨D.carrierᶜ,⟨D,rfl⟩,Finset.mem_compl.mpr hD⟩
  · intro U hU y hy
    obtain ⟨D,rfl⟩ := hU
    exact weighted_missing_after_delete D hw hy

/-- If every part has size at most s, their total is at least 2s,
and some nonempty part is smaller, the residue has size strictly less than s. -/
theorem weighted_missing_residue_lt (C : WeightedCopy A triangleArc w)
    (h : WeightedTriangleCoreRules A w) (hw : ∀ i, w i ≤ s)
    (hno : ∀ x, ¬ A x x) (hb : 2*s ≤ ∑ i, w i)
    {i : Fin 3} (hi : 0 < w i) (lo : w i < s) : C.carrierᶜ.card < s := by
  classical
  let G := missingGraph A
  let W := C.carrierᶜ
  let t := W.card
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa only [C.size] using hi :
    0 < (C.part i).card)
  obtain ⟨E,hE⟩ := h.avoid x
  have large := Finset.card_lt_univ_of_notMem hE
  rw [E.carrier_size] at large
  have te : t = Fintype.card V - ∑ j, w j := by simp [t,W,Finset.card_compl,C.carrier_size]
  have tp : 0 < t := by omega
  have hsize : Fintype.card V = (∑ j, w j) + t := by omega
  have comps (K : G.ConnectedComponent) : K.supp.ncard ≤ s :=
    weighted_missing_support_small h hw hno hb (by omega) tp hsize K
  obtain ⟨y,hy⟩ := Finset.card_pos.mp tp
  have hcl : G.IsClique (W : Set V) := by
    intro a ha b hb ne
    exact ⟨ne,h.outside C a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)⟩
  let K := G.connectedComponentMk y
  have le : t ≤ s :=
    (AdmissibleCliqueCore.clique_card_le_component_support G hcl hy).trans (comps K)
  by_contra hn
  change ¬ t < s at hn
  have ts : t = s := by omega
  have subW : (W : Set V) ⊆ K.supp := by
    intro b hb'
    change G.connectedComponentMk b = G.connectedComponentMk y
    by_cases e : b = y
    · exact congrArg G.connectedComponentMk e
    · exact SimpleGraph.ConnectedComponent.sound (hcl hb' hy e).reachable
  have eqW : (W : Set V) = K.supp := by
    apply Set.eq_of_subset_of_ncard_le subW
    rw [Set.ncard_coe_finset]
    change K.supp.ncard ≤ t
    rw [ts]
    exact comps K
  have closed {a b : V} (ha : a ∈ C.carrier) (e : G.Adj a b) : b ∈ C.carrier := by
    by_contra nb
    have hb' : b ∈ W := Finset.mem_compl.mpr nb
    have hK : b ∈ K.supp := subW hb'
    have hK' : a ∈ K.supp :=
      (SimpleGraph.ConnectedComponent.sound e.reachable).trans hK
    rw [← eqW] at hK'
    exact (Finset.mem_compl.mp hK') ha
  have reaches (y : V) (path : G.Reachable x y) : y ∈ C.part i := by
    rw [SimpleGraph.reachable_eq_reflTransGen] at path
    induction path with
    | refl => exact hx
    | @tail a b r ed ih =>
      have hb' := closed (C.part_subset i ih) ed
      obtain ⟨j,hj⟩ := C.mem_carrier.mp hb'
      have ej : i = j := by
        by_contra ne
        rcases triangleArc_complete i j ne with ee | ee
        · exact ed.2 (Or.inl ((C.cross i j ne _ ih _ hj).mpr ee))
        · exact ed.2 (Or.inr ((C.cross j i (fun h => ne h.symm) _ hj _ ih).mpr ee))
      exact ej.symm ▸ hj
  let J := G.connectedComponentMk x
  have sj : J.supp ⊆ (↑(C.part i) : Set V) := by
    intro b hJ
    exact reaches b (SimpleGraph.ConnectedComponent.exact hJ).symm
  have upper := Set.ncard_le_ncard sj
  rw [Set.ncard_coe_finset,C.size i] at upper
  have hclE : G.IsClique (↑E.carrierᶜ : Set V) := by
    intro a ha b hb ne
    exact ⟨ne,h.outside E a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)⟩
  have lower := AdmissibleCliqueCore.clique_card_le_component_support G hclE (Finset.mem_compl.mpr hE)
  rw [Finset.card_compl,E.carrier_size,← te,ts] at lower
  exact (not_le_of_gt lo) (lower.trans upper)

end OrientedBlowup
