module

public import problems.oriented_tournament_blowup_saturation.lean.clique_components
public import problems.prime_tournament_blowup_saturation.lean.core

/-! The simple graph of missing adjacencies of an active oriented core. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {s t : ℕ}

def missingGraph (A : V → V → Prop) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ Adj A x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq I] in
theorem reach_in_part (D : Copy A Q s) (hQ : Complete Q) {i : I}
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
      exact ed.2 (D.adj_of_classes hQ hn ih hj)
    exact eq.symm ▸ hj

omit [DecidableEq I] in
theorem missing_after_delete (D : Copy A Q s) (hQ : Complete Q)
    {x : V} (hx : x ∉ D.carrierᶜ) :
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
    exact reach_in_part D hQ p hi
  exact (Finset.card_le_card sub).trans (D.size i).le

omit [DecidableEq I] in
theorem nonNbr_upper_with_residue (h : CoreRules A Q s) (hQ : Complete Q)
    (hsize : Fintype.card V = Fintype.card I * s + t) (x : V) :
    (nonNbr A x).card ≤ s+t := by
  classical
  obtain ⟨C,hx⟩ := h.in_copy x
  obtain ⟨i,hxi⟩ := C.mem_carrier.mp hx
  have sub : C.carrier \ C.part i ⊆ (nonNbr A x)ᶜ := by
    intro w hw
    obtain ⟨hwC,hwi⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨j,hwj⟩ := C.mem_carrier.mp hwC
    have ne : i ≠ j := by
      intro e
      exact hwi (e.symm ▸ hwj)
    exact Finset.mem_compl.mpr (fun z => (mem_nonNbr.mp z) (C.adj_of_classes hQ ne hxi hwj))
  have hh := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (C.part_subset i),C.carrier_size,C.size,Finset.card_compl,hsize] at hh
  have hq : s ≤ Fintype.card I * s := calc
    s = (C.part i).card := (C.size i).symm
    _ ≤ C.carrier.card := Finset.card_le_card (C.part_subset i)
    _ = _ := C.carrier_size
  have hn := Finset.card_le_univ (nonNbr A x)
  rw [hsize] at hn
  omega

omit [DecidableEq I] in
theorem missing_degree_upper [DecidableRel (missingGraph A).Adj]
    (h : CoreRules A Q s) (hQ : Complete Q) (hno : ∀ x, ¬ A x x)
    (hsize : Fintype.card V = Fintype.card I * s + t) (x : V) :
    (missingGraph A).degree x ≤ s+t-1 := by
  classical
  let G := missingGraph A
  have hn : x ∉ G.neighborFinset x := by simp
  have sub : insert x (G.neighborFinset x) ⊆ nonNbr A x := by
    intro w hw
    rcases Finset.mem_insert.mp hw with e | e
    · subst w
      exact self_mem_nonNbr hno x
    · exact mem_nonNbr.mpr (((G.mem_neighborFinset x w).mp e).2)
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn,SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hi := nonNbr_upper_with_residue h hQ hsize x
  change G.degree x ≤ s+t-1
  omega

omit [DecidableEq I] in
theorem missing_support_small (h : CoreRules A Q s)
    (hQ : Complete Q) (hno : ∀ x, ¬ A x x) (hq : 2 ≤ Fintype.card I)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hsize : Fintype.card V = Fintype.card I * s + t)
    (C : (missingGraph A).ConnectedComponent) : C.supp.ncard ≤ s := by
  classical
  let admissible : Finset V → Prop := fun U => ∃ D : Copy A Q s, U = D.carrierᶜ
  apply AdmissibleCliqueCore.component_supports_small_of_blowup_cover
    (missingGraph A) hq hs ht hsize (missing_degree_upper h hQ hno hsize) admissible _ _ _ C
  · intro U hU
    obtain ⟨D,rfl⟩ := hU
    constructor
    · rw [Finset.card_compl, D.carrier_size, hsize]
      omega
    · intro a ha b hb hn
      exact ⟨hn,h.outside D a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)⟩
  · intro x
    obtain ⟨D,hD⟩ := h.avoid x
    exact ⟨D.carrierᶜ,⟨D,rfl⟩,Finset.mem_compl.mpr hD⟩
  · intro U hU B
    obtain ⟨D,rfl⟩ := hU
    refine B.ind (fun x => ?_)
    rw [← AdmissibleCliqueCore.card_component_eq_support (missingGraph A) D.carrierᶜ x.1 x.2]
    exact missing_after_delete D hQ x.2

omit [DecidableEq I] in
theorem active_core_positive_residue (C : Copy A Q s) (h : CoreRules A Q s)
    (hq : 2 ≤ Fintype.card I) (hs : 1 ≤ s) : 0 < C.carrierᶜ.card := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size i]; omega : 0 < (C.part i).card)
  obtain ⟨D,hd⟩ := h.avoid x
  have large := Finset.card_lt_univ_of_notMem hd
  rw [D.carrier_size] at large
  rw [Finset.card_compl,C.carrier_size]
  omega

omit [DecidableEq I] in
theorem missing_residue_le (C : Copy A Q s) (h : CoreRules A Q s)
    (hQ : Complete Q) (hno : ∀ x, ¬ A x x) (hq : 2 ≤ Fintype.card I)
    (hs : 1 ≤ s) : C.carrierᶜ.card ≤ s := by
  classical
  have ht := active_core_positive_residue C h hq hs
  have hsize : Fintype.card V = Fintype.card I * s + C.carrierᶜ.card := by
    have le := Finset.card_le_univ C.carrier
    rw [Finset.card_compl,C.carrier_size]
    rw [C.carrier_size] at le
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ht
  have hcl : (missingGraph A).IsClique (↑C.carrierᶜ : Set V) := by
    intro a ha b hb ne
    exact ⟨ne,h.outside C a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)⟩
  apply (AdmissibleCliqueCore.clique_card_le_component_support (missingGraph A) hcl hx).trans
  exact missing_support_small h hQ hno hq hs ht hsize _

end OrientedBlowup
