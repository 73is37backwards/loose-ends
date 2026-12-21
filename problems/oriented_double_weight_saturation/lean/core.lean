module

public import problems.oriented_distinct_weight_saturation.lean.main
public import problems.oriented_tournament_blowup_saturation.lean.missing_graph_bridge

/-! Forced missing-adjacency components and arc count for one doubled class. -/

@[expose] public section

/-! Missing-adjacency components for arbitrary weighted tournament copies. -/


namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {s t : ℕ}

structure GeneralWeightedCoreRules (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ) : Prop where
  outside : ∀ C : WeightedCopy A Q w, C.OutsideIndependent
  avoid : ∀ x : V, ∃ C : WeightedCopy A Q w, x ∉ C.carrier
  active : ∀ x : V, ∃ y, Adj A x y


omit [DecidableEq I] in
theorem general_weighted_reach_in_part (D : WeightedCopy A Q w) (hQ : Complete Q) {i : I}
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
      rcases hQ i j hn with e | e
      · exact ed.2 (Or.inl ((D.cross i j hn _ ih _ hj).mpr e))
      · exact ed.2 (Or.inr ((D.cross j i (fun e => hn e.symm) _ hj _ ih).mpr e))
    exact eq.symm ▸ hj

omit [DecidableEq I] in
theorem general_weighted_missing_after_delete (D : WeightedCopy A Q w) (hQ : Complete Q)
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
    exact general_weighted_reach_in_part D hQ p hi
  exact (Finset.card_le_card sub).trans ((D.size i).le.trans (hw i))

omit [Fintype V] [DecidableEq I] in
theorem general_weighted_core_in_copy (h : GeneralWeightedCoreRules A Q w) (x : V) :
    ∃ C : WeightedCopy A Q w, x ∈ C.carrier := by
  obtain ⟨b,hb⟩ := h.active x
  obtain ⟨D,hd⟩ := h.avoid b
  exact ⟨D,by by_contra hx; exact h.outside D x hx b hd hb⟩

omit [DecidableEq I] in
theorem general_weighted_nonNbr_upper (h : GeneralWeightedCoreRules A Q w) (hQ : Complete Q)
    (hw : ∀ i, w i ≤ s)
    (hsize : Fintype.card V = (∑ i, w i) + t) (x : V) :
    (nonNbr A x).card ≤ s+t := by
  classical
  obtain ⟨C,hx⟩ := general_weighted_core_in_copy h x
  obtain ⟨i,hxi⟩ := C.mem_carrier.mp hx
  have sub : C.carrier \ C.part i ⊆ (nonNbr A x)ᶜ := by
    intro y hy
    obtain ⟨hyC,hyi⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨j,hyj⟩ := C.mem_carrier.mp hyC
    have ne : i ≠ j := fun e => hyi (e.symm ▸ hyj)
    refine Finset.mem_compl.mpr (fun z => (mem_nonNbr.mp z) ?_)
    rcases hQ i j ne with e | e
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

omit [DecidableEq I] in
theorem general_weighted_missing_degree [DecidableRel (missingGraph A).Adj]
    (h : GeneralWeightedCoreRules A Q w) (hQ : Complete Q) (hw : ∀ i, w i ≤ s) (hno : ∀ x, ¬ A x x)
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
  have hi := general_weighted_nonNbr_upper h hQ hw hsize x
  change G.degree x ≤ s+t-1
  omega

omit [DecidableEq I] in
theorem general_weighted_missing_support_small (h : GeneralWeightedCoreRules A Q w) (hQ : Complete Q)
    (hw : ∀ i, w i ≤ s) (hno : ∀ x, ¬ A x x) (hb : 2*s ≤ ∑ i, w i)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hsize : Fintype.card V = (∑ i, w i) + t)
    (C : (missingGraph A).ConnectedComponent) : C.supp.ncard ≤ s := by
  classical
  let admissible : Finset V → Prop := fun U => ∃ D : WeightedCopy A Q w, U = D.carrierᶜ
  refine C.ind (fun x => ?_)
  rw [← AdmissibleCliqueCore.card_component_empty_eq_support (missingGraph A) x]
  have high : 2*s+t ≤ Fintype.card V := by omega
  refine AdmissibleCliqueCore.components_small_of_clique_covers
    (missingGraph A) hs ht high (general_weighted_missing_degree h hQ hw hno hsize)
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
    exact general_weighted_missing_after_delete D hQ hw hy


end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {u t : ℕ}

def oneDoubleWeight (h : I) (u : ℕ) (i : I) : ℕ := if i=h then 2*u else u

theorem oneDoubleWeight_sum (h : I) (u : ℕ) :
    (∑ i, oneDoubleWeight h u i) = (Fintype.card I+1)*u := by
  classical
  have E := Finset.sum_erase_add (Finset.univ : Finset I) (oneDoubleWeight h u)
    (Finset.mem_univ h)
  have rest : (∑ i ∈ (Finset.univ : Finset I).erase h, oneDoubleWeight h u i) =
      (Fintype.card I-1)*u := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset I).erase h, u := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ h)]
  rw [rest,show oneDoubleWeight h u h = 2*u by simp [oneDoubleWeight]] at E
  have n : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨h⟩
  have f : Fintype.card I + 1 = (Fintype.card I-1)+2 := by omega
  rw [f,Nat.add_mul]
  exact E.symm

omit [Fintype V] [DecidableEq I] in
theorem general_weighted_omit_same_component (rules : GeneralWeightedCoreRules A Q w)
    (C : WeightedCopy A Q w) {x y : V} (hx : x ∉ C.carrier) (hy : y ∉ C.carrier) :
    (missingGraph A).connectedComponentMk x = (missingGraph A).connectedComponentMk y := by
  by_cases e : x=y
  · exact congrArg (missingGraph A).connectedComponentMk e
  · exact SimpleGraph.ConnectedComponent.sound
      (show (missingGraph A).Adj x y from ⟨e,rules.outside C x hx y hy⟩).reachable

omit [DecidableEq I] in
theorem general_weighted_component_lower (rules : GeneralWeightedCoreRules A Q w)
    (hsize : Fintype.card V = (∑ i, w i) + t)
    (B : (missingGraph A).ConnectedComponent) : t ≤ B.supp.ncard := by
  classical
  refine B.ind (fun x => ?_)
  obtain ⟨D,hx⟩ := rules.avoid x
  have hcl : (missingGraph A).IsClique (↑D.carrierᶜ : Set V) := by
    intro a ha b hb hn
    exact ⟨hn,rules.outside D a (Finset.mem_compl.mp ha) b (Finset.mem_compl.mp hb)⟩
  have eq : D.carrierᶜ.card = t := by rw [Finset.card_compl,D.carrier_size,hsize]; omega
  exact eq ▸ AdmissibleCliqueCore.clique_card_le_component_support (missingGraph A)
    hcl (Finset.mem_compl.mpr hx)

noncomputable def weightedMissingBlock (B : (missingGraph A).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => (missingGraph A).connectedComponentMk x = B)

omit [DecidableEq V] in
theorem weightedMissingBlock_mem (B : (missingGraph A).ConnectedComponent) (x : V) :
    x ∈ weightedMissingBlock B ↔ (missingGraph A).connectedComponentMk x = B := by
  classical
  simp [weightedMissingBlock]

omit [DecidableEq V] in
theorem weightedMissingBlock_card (B : (missingGraph A).ConnectedComponent) :
    (weightedMissingBlock B).card = B.supp.ncard := by
  have e : (↑(weightedMissingBlock B) : Set V) = B.supp := by
    ext x
    exact weightedMissingBlock_mem B x
  rw [← e,Set.ncard_coe_finset]

omit [DecidableEq V] in
theorem weightedMissingBlock_disjoint {B D : (missingGraph A).ConnectedComponent} (ne : B ≠ D) :
    Disjoint (weightedMissingBlock B) (weightedMissingBlock D) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact ne (((weightedMissingBlock_mem B x).mp hx).symm.trans ((weightedMissingBlock_mem D x).mp hy))

omit [DecidableEq V] in
theorem weightedMissingBlock_nonempty (B : (missingGraph A).ConnectedComponent) :
    (weightedMissingBlock B).Nonempty := by
  refine B.ind (fun x => ⟨x,?_⟩)
  exact (weightedMissingBlock_mem _ _).mpr rfl

theorem weightedMissingBlock_third (hV : 4*u < Fintype.card V)
    (small : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card ≤ 2*u)
    (B D : (missingGraph A).ConnectedComponent) :
    ∃ E : (missingGraph A).ConnectedComponent, E ≠ B ∧ E ≠ D := by
  classical
  let F := weightedMissingBlock B ∪ weightedMissingBlock D
  have hc : F.card < Fintype.card V := by
    have le := Finset.card_union_le (weightedMissingBlock B) (weightedMissingBlock D)
    have h₁ := small B
    have h₂ := small D
    change F.card ≤ _ at le
    omega
  have missing : ∃ z, z ∉ F := by
    by_contra h
    push Not at h
    have e : F = Finset.univ := Finset.eq_univ_of_forall h
    rw [e,Finset.card_univ] at hc
    exact (lt_irrefl _) hc
  obtain ⟨z,hz⟩ := missing
  refine ⟨(missingGraph A).connectedComponentMk z,?_,?_⟩
  · intro e
    exact hz (Finset.mem_union.mpr (Or.inl ((weightedMissingBlock_mem B z).mpr e)))
  · intro e
    exact hz (Finset.mem_union.mpr (Or.inr ((weightedMissingBlock_mem D z).mpr e)))

omit [DecidableEq I] in
theorem general_weighted_block_in_part (D : WeightedCopy A Q w) (hQ : Complete Q)
    (B : (missingGraph A).ConnectedComponent) (sub : weightedMissingBlock B ⊆ D.carrier) :
    ∃ i, weightedMissingBlock B ⊆ D.part i := by
  classical
  obtain ⟨x,hx⟩ := weightedMissingBlock_nonempty B
  obtain ⟨i,hi⟩ := D.mem_carrier.mp (sub hx)
  refine ⟨i,fun y hy => ?_⟩
  have eq := ((weightedMissingBlock_mem B x).mp hx).trans ((weightedMissingBlock_mem B y).mp hy).symm
  have p := SimpleGraph.ConnectedComponent.exact eq
  rw [SimpleGraph.reachable_eq_reflTransGen] at p
  clear eq hy
  induction p with
  | refl => exact hi
  | @tail a b r ed ih =>
    have reach : (missingGraph A).Reachable x b := by
      rw [SimpleGraph.reachable_eq_reflTransGen]
      exact Relation.ReflTransGen.tail r ed
    have er := SimpleGraph.ConnectedComponent.sound reach
    have hb : b ∈ weightedMissingBlock B :=
      (weightedMissingBlock_mem B b).mpr (er.symm.trans ((weightedMissingBlock_mem B x).mp hx))
    obtain ⟨j,hj⟩ := D.mem_carrier.mp (sub hb)
    have ij : i = j := by
      by_contra hn
      rcases hQ i j hn with e|e
      · exact ed.2 (Or.inl ((D.cross i j hn _ ih _ hj).mpr e))
      · exact ed.2 (Or.inr ((D.cross j i (fun e => hn e.symm) _ hj _ ih).mpr e))
    exact ij.symm ▸ hj

omit [DecidableEq I] in
theorem general_weighted_unaffected_block (rules : GeneralWeightedCoreRules A Q w)
    (D : WeightedCopy A Q w) {x : V} (hx : x ∉ D.carrier)
    (B : (missingGraph A).ConnectedComponent) (ne : B ≠ (missingGraph A).connectedComponentMk x) :
    weightedMissingBlock B ⊆ D.carrier := by
  intro y hy
  by_contra hyD
  exact ne (((weightedMissingBlock_mem B y).mp hy).symm.trans
    (general_weighted_omit_same_component rules D hyD hx))

theorem oneDouble_at_most_one_big (h : I) (hQ : Complete Q)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hV : 4*u < Fintype.card V)
    (small : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card ≤ 2*u)
    {B D : (missingGraph A).ConnectedComponent}
    (hB : u < (weightedMissingBlock B).card) (hD : u < (weightedMissingBlock D).card) :
    B = D := by
  classical
  by_contra ne
  obtain ⟨E,eB,eD⟩ := weightedMissingBlock_third hV small B D
  obtain ⟨x,hx⟩ := weightedMissingBlock_nonempty E
  obtain ⟨C,hxC⟩ := rules.avoid x
  have ex := (weightedMissingBlock_mem E x).mp hx
  obtain ⟨i,hi⟩ := general_weighted_block_in_part C hQ B
    (general_weighted_unaffected_block rules C hxC B (ex.symm ▸ eB.symm))
  obtain ⟨j,hj⟩ := general_weighted_block_in_part C hQ D
    (general_weighted_unaffected_block rules C hxC D (ex.symm ▸ eD.symm))
  have ih : i = h := by
    by_contra no
    have c := Finset.card_le_card hi
    rw [C.size,oneDoubleWeight,ite_eq_right no] at c
    omega
  have jh : j = h := by
    by_contra no
    have c := Finset.card_le_card hj
    rw [C.size,oneDoubleWeight,ite_eq_right no] at c
    omega
  have sub : weightedMissingBlock B ∪ weightedMissingBlock D ⊆ C.part h :=
    Finset.union_subset (ih ▸ hi) (jh ▸ hj)
  have c := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint (weightedMissingBlock_disjoint ne),C.size,oneDoubleWeight,ite_eq_left rfl] at c
  omega

theorem oneDouble_residue_at_most (h : I) (hQ : Complete Q)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hV : 4*u < Fintype.card V)
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + t)
    (small : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card ≤ 2*u) :
    t ≤ u := by
  classical
  by_contra no
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let B := (missingGraph A).connectedComponentMk x
  obtain ⟨D,hn,Dn⟩ := weightedMissingBlock_third hV small B B
  have lb : u < (weightedMissingBlock B).card := by
    rw [weightedMissingBlock_card]
    exact (by omega : u < t).trans_le (general_weighted_component_lower rules hsize B)
  have ld : u < (weightedMissingBlock D).card := by
    rw [weightedMissingBlock_card]
    exact (by omega : u < t).trans_le (general_weighted_component_lower rules hsize D)
  exact hn ((oneDouble_at_most_one_big h hQ rules hV small lb ld).symm)

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

noncomputable instance weightedCCFintype : Fintype (missingGraph A).ConnectedComponent :=
  Fintype.ofFinite _

theorem weightedMissingBlock_sum :
    (∑ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card) =
      Fintype.card V := by
  classical
  have E : (Finset.univ : Finset (missingGraph A).ConnectedComponent).biUnion
      weightedMissingBlock = (Finset.univ : Finset V) := by
    ext x
    simp [weightedMissingBlock_mem]
  rw [← Finset.card_univ,← E,Finset.card_biUnion]
  intro B _ D _ hne
  exact weightedMissingBlock_disjoint hne

omit [DecidableEq I] in
theorem oneDouble_big_size
    (hV : Fintype.card V = (Fintype.card I+2)*u)
    (small : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card ≤ 2*u)
    (big : (missingGraph A).ConnectedComponent) (hbig : u < (weightedMissingBlock big).card)
    (light : ∀ B : (missingGraph A).ConnectedComponent,
      B ≠ big → (weightedMissingBlock B).card = u) :
    (weightedMissingBlock big).card = 2*u := by
  classical
  let J := (missingGraph A).ConnectedComponent
  have e := Finset.sum_erase_add (Finset.univ : Finset J)
    (fun B => (weightedMissingBlock B).card) (Finset.mem_univ big)
  have rest : (∑ B ∈ (Finset.univ : Finset J).erase big, (weightedMissingBlock B).card) =
      (Fintype.card J - 1)*u := by
    calc
      _ = ∑ _B ∈ (Finset.univ : Finset J).erase big, u := by
        apply Finset.sum_congr rfl
        intro B hb
        exact light B (Finset.mem_erase.mp hb).1
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ big),J]
  rw [rest,weightedMissingBlock_sum,hV] at e
  have d : u ∣ (weightedMissingBlock big).card := by
    exact (Nat.dvd_add_iff_right (dvd_mul_left u (Fintype.card J - 1))).mpr
      (e.symm ▸ (dvd_mul_left u (Fintype.card I + 2)))
  obtain ⟨k,hk⟩ := d
  have le := small big
  have k₂ : 2 ≤ k := by
    by_contra hn
    have le' := Nat.mul_le_mul_left u (by omega : k ≤ 1)
    rw [Nat.mul_one,← hk] at le'
    omega
  apply le_antisymm le
  rw [hk,Nat.mul_comm 2 u]
  exact Nat.mul_le_mul_left u k₂

theorem oneDouble_choose_light
    (hV : 4*u < Fintype.card V)
    (big B D : (missingGraph A).ConnectedComponent)
    (hbig : (weightedMissingBlock big).card = 2*u)
    (light : ∀ E : (missingGraph A).ConnectedComponent, E ≠ big →
      (weightedMissingBlock E).card = u) :
    ∃ E : (missingGraph A).ConnectedComponent, E ≠ big ∧ E ≠ B ∧ E ≠ D := by
  classical
  have hU : (weightedMissingBlock big ∪ weightedMissingBlock B).card ≤ 3*u := by
    by_cases h : B = big
    · simp [h,hbig]
      omega
    · have hC := Finset.card_union_le (weightedMissingBlock big) (weightedMissingBlock B)
      rw [hbig,light B h] at hC
      omega
  let F := weightedMissingBlock big ∪ weightedMissingBlock B ∪ weightedMissingBlock D
  have hc : F.card < Fintype.card V := by
    by_cases h : D = big
    · have e : F = weightedMissingBlock big ∪ weightedMissingBlock B := by
        dsimp [F]
        rw [h]
        exact Finset.union_eq_left.mpr Finset.subset_union_left
      rw [e]
      omega
    · have hC := Finset.card_union_le (weightedMissingBlock big ∪ weightedMissingBlock B)
        (weightedMissingBlock D)
      rw [light D h] at hC
      change F.card ≤ _ at hC
      omega
  have missing : ∃ z, z ∉ F := by
    by_contra h
    push Not at h
    have e : F = Finset.univ := Finset.eq_univ_of_forall h
    rw [e,Finset.card_univ] at hc
    exact (lt_irrefl _) hc
  obtain ⟨z,hz⟩ := missing
  refine ⟨(missingGraph A).connectedComponentMk z,?_,?_,?_⟩
  · intro e
    exact hz (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl ((weightedMissingBlock_mem big z).mpr e)))))
  · intro e
    exact hz (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr ((weightedMissingBlock_mem B z).mpr e)))))
  · intro e
    exact hz (Finset.mem_union.mpr (Or.inr ((weightedMissingBlock_mem D z).mpr e)))

structure OneDoubleLightCard (A : V → V → Prop) (Q : I → I → Prop) (h : I) (u : ℕ)
    (E : (missingGraph A).ConnectedComponent) where
  copy : WeightedCopy A Q (oneDoubleWeight h u)
  label : {B : (missingGraph A).ConnectedComponent // B ≠ E} ≃ I
  keeps : ∀ B, weightedMissingBlock B.1 ⊆ copy.part (label B)

theorem oneDouble_light_card (h : I) (hQ : Complete Q) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (big E : (missingGraph A).ConnectedComponent) (ne : E ≠ big)
    (hbig : (weightedMissingBlock big).card = 2*u)
    (light : ∀ B, B ≠ big → (weightedMissingBlock B).card = u) :
    Nonempty (OneDoubleLightCard A Q h u E) := by
  classical
  obtain ⟨x,hx⟩ := weightedMissingBlock_nonempty E
  obtain ⟨D,hxD⟩ := rules.avoid x
  have ex := (weightedMissingBlock_mem E x).mp hx
  have omitted : D.carrierᶜ = weightedMissingBlock E := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact (weightedMissingBlock_mem E y).mpr
        ((general_weighted_omit_same_component rules D (Finset.mem_compl.mp hy) hxD).trans ex)
    · rw [light E ne,Finset.card_compl,D.carrier_size,hsize]
      omega
  let J := {B : (missingGraph A).ConnectedComponent // B ≠ E}
  have sub (B : J) : weightedMissingBlock B.1 ⊆ D.carrier :=
    general_weighted_unaffected_block rules D hxD B.1 (ex.symm ▸ B.2)
  have p (B : J) : ∃ i, weightedMissingBlock B.1 ⊆ D.part i :=
    general_weighted_block_in_part D hQ B.1 (sub B)
  let f (B : J) : I := Classical.choose (p B)
  have hf (B : J) : weightedMissingBlock B.1 ⊆ D.part (f B) := Classical.choose_spec (p B)
  have he : f ⟨big,ne.symm⟩ = h := by
    by_contra hn
    have c := Finset.card_le_card (hf ⟨big,ne.symm⟩)
    rw [hbig,D.size,oneDoubleWeight,ite_eq_right hn] at c
    omega
  have full : weightedMissingBlock big = D.part h := by
    have eq : D.part (f ⟨big,ne.symm⟩) = D.part h := congrArg D.part he
    have sub' : weightedMissingBlock big ⊆ D.part h := eq ▸ hf ⟨big,ne.symm⟩
    apply Finset.eq_of_subset_of_card_le sub'
    rw [hbig,D.size,oneDoubleWeight,ite_eq_left rfl]
  have hits (B : J) (e : f B = h) : B.1 = big := by
    obtain ⟨z,hz⟩ := weightedMissingBlock_nonempty B.1
    have hD : z ∈ D.part h := (congrArg D.part e) ▸ hf B hz
    rw [← full] at hD
    exact ((weightedMissingBlock_mem B.1 z).mp hz).symm.trans ((weightedMissingBlock_mem big z).mp hD)
  have inj : Function.Injective f := by
    intro B C eq
    by_cases e : f B = h
    · exact Subtype.ext ((hits B e).trans (hits C (eq.symm.trans e)).symm)
    · have hBN : B.1 ≠ big := by
        intro nn
        have en : B = ⟨big,ne.symm⟩ := Subtype.ext nn
        exact e (en ▸ he)
      have hCN : C.1 ≠ big := by
        intro nn
        have en : C = ⟨big,ne.symm⟩ := Subtype.ext nn
        exact e (eq.trans (en ▸ he))
      have whole (Y : J) (lightY : Y.1 ≠ big) (hy : f Y ≠ h) :
          weightedMissingBlock Y.1 = D.part (f Y) := by
        apply Finset.eq_of_subset_of_card_le (hf Y)
        rw [light _ lightY,D.size,oneDoubleWeight,ite_eq_right hy]
      have h₁ := whole B hBN e
      have h₂ := whole C hCN (fun h => e (eq.trans h))
      rw [← eq,← h₁] at h₂
      obtain ⟨z,hz⟩ := weightedMissingBlock_nonempty C.1
      have hzB : z ∈ weightedMissingBlock B.1 := h₂ ▸ hz
      exact Subtype.ext (((weightedMissingBlock_mem B.1 z).mp hzB).symm.trans
        ((weightedMissingBlock_mem C.1 z).mp hz))
  have onto : Function.Surjective f := by
    intro i
    have ct : 0 < (D.part i).card := by
      rw [D.size,oneDoubleWeight]
      split <;> omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp ct
    let B := (missingGraph A).connectedComponentMk z
    have n : B ≠ E := by
      intro e
      have zz := (weightedMissingBlock_mem E z).mpr e
      rw [← omitted] at zz
      exact (Finset.mem_compl.mp zz) (D.part_subset i hz)
    have zB : z ∈ weightedMissingBlock B := (weightedMissingBlock_mem B z).mpr rfl
    exact ⟨⟨B,n⟩,D.unique_part (hf ⟨B,n⟩ zB) hz⟩
  exact ⟨⟨D,Equiv.ofBijective f ⟨inj,onto⟩,hf⟩⟩

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

noncomputable def weightedBlockRep (B : (missingGraph A).ConnectedComponent) : V :=
  Classical.choose (weightedMissingBlock_nonempty B)

omit [DecidableEq V] in
theorem weightedBlockRep_mem (B : (missingGraph A).ConnectedComponent) :
    weightedBlockRep B ∈ weightedMissingBlock B :=
  Classical.choose_spec (weightedMissingBlock_nonempty B)

theorem oneDouble_uniform_of_big (h : I) (hQ : Complete Q) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hV : 4*u < Fintype.card V)
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (big : (missingGraph A).ConnectedComponent)
    (hbig : (weightedMissingBlock big).card = 2*u)
    (light : ∀ B, B ≠ big → (weightedMissingBlock B).card = u)
    {B D : (missingGraph A).ConnectedComponent} (ne : B ≠ D)
    {x y : V} (hx : x ∈ weightedMissingBlock B) (hy : y ∈ weightedMissingBlock D) :
    A x y ↔ A (weightedBlockRep B) (weightedBlockRep D) := by
  obtain ⟨E,neBig,neB,neD⟩ := oneDouble_choose_light hV big B D hbig light
  obtain ⟨C⟩ := oneDouble_light_card h hQ hu rules hsize big E neBig hbig light
  have Bn : B ≠ E := neB.symm
  have Dn : D ≠ E := neD.symm
  have n : C.label ⟨B,Bn⟩ ≠ C.label ⟨D,Dn⟩ :=
    fun e => ne (congrArg Subtype.val (C.label.injective e))
  exact (C.copy.cross _ _ n _ (C.keeps ⟨B,Bn⟩ hx) _ (C.keeps ⟨D,Dn⟩ hy)).trans
    (C.copy.cross _ _ n _ (C.keeps ⟨B,Bn⟩ (weightedBlockRep_mem B)) _
      (C.keeps ⟨D,Dn⟩ (weightedBlockRep_mem D))).symm

theorem general_weighted_prime_separates_pair (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    {a b : I} (ne : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b ∧ ¬ (Q c a ↔ Q c b) := by
  classical
  by_contra bad
  push Not at bad
  let M : Set I := {a,b}
  have ab : ∀ c ∉ M, Q c a ↔ Q c b := by
    intro c hc
    exact bad c (fun e => hc (by simp [M,e])) (fun e => hc (by simp [M,e]))
  have hM : IsModule Q M := by
    intro k hk x hx y hy
    have Hx : x = a ∨ x = b := by simpa [M] using hx
    have Hy : y = a ∨ y = b := by simpa [M] using hy
    rcases Hx with rfl|rfl <;> rcases Hy with rfl|rfl
    · rfl
    · exact ab k hk
    · exact (ab k hk).symm
    · rfl
  rcases hp M hM with h|h
  · exact ne (h (by simp [M]) (by simp [M]))
  · have eq : ({a,b} : Finset I) = Finset.univ := by
      ext k
      have hh : k ∈ M := by rw [h]; exact Set.mem_univ _
      simp [M] at hh
      simp [hh]
    have lc := Finset.card_le_two (a := a) (b := b)
    rw [eq,Finset.card_univ] at lc
    omega

theorem oneDouble_big_impossible (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hV : 4*u < Fintype.card V)
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (big : (missingGraph A).ConnectedComponent)
    (hbig : (weightedMissingBlock big).card = 2*u)
    (light : ∀ B, B ≠ big → (weightedMissingBlock B).card = u) : False := by
  classical
  let J := (missingGraph A).ConnectedComponent
  have uniform {B D : J} (ne : B ≠ D) {x y : V} (hx : x ∈ weightedMissingBlock B)
      (hy : y ∈ weightedMissingBlock D) : A x y ↔ A (weightedBlockRep B) (weightedBlockRep D) :=
    oneDouble_uniform_of_big h hQ hu rules hV hsize big hbig light ne hx hy
  obtain ⟨E,nE,_,_⟩ := oneDouble_choose_light hV big big big hbig light
  obtain ⟨L⟩ := oneDouble_light_card h hQ hu rules hsize big E nE hbig light
  have more : Fintype.card I < Fintype.card J := by
    have eq := Fintype.card_congr L.label
    rw [Fintype.card_subtype_compl (fun B : J => B = E),Fintype.card_subtype_eq] at eq
    omega
  obtain ⟨b,hb⟩ := weightedMissingBlock_nonempty big
  obtain ⟨D,hD⟩ := rules.avoid b
  have be := (weightedMissingBlock_mem big b).mp hb
  have residual : ∃ z, z ∈ weightedMissingBlock big ∧ z ∈ D.carrier := by
    by_contra hn
    push Not at hn
    have sub : weightedMissingBlock big ⊆ D.carrierᶜ := fun x hx =>
      Finset.mem_compl.mpr (hn x hx)
    have hc := Finset.card_le_card sub
    rw [hbig,Finset.card_compl,D.carrier_size,hsize] at hc
    omega
  obtain ⟨z,hz,hzD⟩ := residual
  let p (B : J) : V := if B=big then z else weightedBlockRep B
  have pMem (B : J) : p B ∈ weightedMissingBlock B := by
    by_cases h : B=big
    · simpa [p,h] using hz
    · simpa [p,h] using weightedBlockRep_mem B
  have lightKeep (B : J) (ne : B ≠ big) : weightedMissingBlock B ⊆ D.carrier :=
    general_weighted_unaffected_block rules D hD B (be.symm ▸ ne)
  have pKeep (B : J) : p B ∈ D.carrier := by
    by_cases e : B=big
    · simpa [p,e] using hzD
    · exact lightKeep B e (pMem B)
  let f (B : J) := Classical.choose (D.mem_carrier.mp (pKeep B))
  have hf (B : J) : p B ∈ D.part (f B) := Classical.choose_spec (D.mem_carrier.mp (pKeep B))
  have lightIn (B : J) (ne : B ≠ big) : weightedMissingBlock B ⊆ D.part (f B) := by
    obtain ⟨i,hi⟩ := general_weighted_block_in_part D hQ B (lightKeep B ne)
    have e := D.unique_part (hi (pMem B)) (hf B)
    exact e ▸ hi
  have notInj : ¬ Function.Injective f := by
    intro inj
    exact (not_le_of_gt more) (Fintype.card_le_of_injective f inj)
  unfold Function.Injective at notInj
  push Not at notInj
  obtain ⟨B,C,eq,ne⟩ := notInj
  have noThree (X Y Z : J) (nXY : X ≠ Y) (nXZ : X ≠ Z) (nYZ : Y ≠ Z)
      (lX : X ≠ big) (lY : Y ≠ big) (hx : f X = f Z) (hy : f Y = f Z) : False := by
    let S := weightedMissingBlock X ∪ weightedMissingBlock Y
    have np : p Z ∉ S := by
      intro hS
      rcases Finset.mem_union.mp hS with hS|hS
      · exact nXZ (((weightedMissingBlock_mem X _).mp hS).symm.trans
          ((weightedMissingBlock_mem Z _).mp (pMem Z)))
      · exact nYZ (((weightedMissingBlock_mem Y _).mp hS).symm.trans
          ((weightedMissingBlock_mem Z _).mp (pMem Z)))
    have sub : insert (p Z) S ⊆ D.part (f Z) := Finset.insert_subset_iff.mpr
      ⟨hf Z,Finset.union_subset (hx ▸ lightIn X lX) (hy ▸ lightIn Y lY)⟩
    have lc := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem np,show S.card = u+u by
      rw [Finset.card_union_of_disjoint (weightedMissingBlock_disjoint nXY),light X lX,light Y lY],
      D.size,oneDoubleWeight] at lc
    split at lc <;> omega
  have distinctOutside (T : J) (tB : T ≠ B) (tC : T ≠ C) : f T ≠ f B := by
    intro et
    by_cases hb : B=big
    · have hC : C ≠ big := hb ▸ ne.symm
      have hT : T ≠ big := hb ▸ tB
      exact noThree C T B tC.symm ne.symm tB hC hT eq.symm et
    · by_cases hc : C=big
      · have hT : T ≠ big := hc ▸ tC
        exact noThree B T C tB.symm ne tC hb hT eq (et.trans eq)
      · exact noThree B C T ne tB.symm tC.symm hb hc et.symm (eq.symm.trans et.symm)
  have twin (T : J) (tB : T ≠ B) (tC : T ≠ C) :
      A (weightedBlockRep T) (weightedBlockRep B) ↔ A (weightedBlockRep T) (weightedBlockRep C) := by
    have n := distinctOutside T tB tC
    have n' : f T ≠ f C := eq ▸ n
    exact (uniform tB (pMem T) (pMem B)).symm.trans
      ((D.cross _ _ n _ (hf T) _ (hf B)).trans
      ((show Q (f T) (f B) ↔ Q (f T) (f C) by rw [eq]).trans
      ((D.cross _ _ n' _ (hf T) _ (hf C)).symm.trans (uniform tC (pMem T) (pMem C)))))
  obtain ⟨S,Sn,SB,SC⟩ := oneDouble_choose_light hV big B C hbig light
  obtain ⟨K⟩ := oneDouble_light_card h hQ hu rules hsize big S Sn hbig light
  let B' : {T : J // T ≠ S} := ⟨B,SB.symm⟩
  let C' : {T : J // T ≠ S} := ⟨C,SC.symm⟩
  have ne' : K.label B' ≠ K.label C' := fun e => ne (congrArg Subtype.val (K.label.injective e))
  obtain ⟨i,ib,ic,kn⟩ := general_weighted_prime_separates_pair hp hq ne'
  let T' := K.label.symm i
  have ti : K.label T' = i := K.label.apply_symm_apply i
  have tb : K.label T' ≠ K.label B' := ti.symm ▸ ib
  have tc : K.label T' ≠ K.label C' := ti.symm ▸ ic
  have nB : T'.1 ≠ B := fun h => tb (congrArg K.label (Subtype.ext h))
  have nC : T'.1 ≠ C := fun h => tc (congrArg K.label (Subtype.ext h))
  have hTB := K.copy.cross _ _ tb _ (K.keeps T' (weightedBlockRep_mem T'.1)) _
    (K.keeps B' (weightedBlockRep_mem B))
  have hTC := K.copy.cross _ _ tc _ (K.keeps T' (weightedBlockRep_mem T'.1)) _
    (K.keeps C' (weightedBlockRep_mem C))
  rw [ti] at hTB hTC
  exact kn (hTB.symm.trans ((twin T'.1 nB nC).trans hTC))

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ} {u t : ℕ}

theorem oneDouble_equal_blocks_of_residue (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u) (hA : Oriented A)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + t) (ht : u ≤ t) :
    t = u ∧ ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u := by
  classical
  have large : 4*u ≤ ∑ i, oneDoubleWeight h u i := by
    rw [oneDoubleWeight_sum]
    exact Nat.mul_le_mul_right u (by omega)
  have hV : 4*u < Fintype.card V := by omega
  have small (B : (missingGraph A).ConnectedComponent) : (weightedMissingBlock B).card ≤ 2*u := by
    rw [weightedMissingBlock_card]
    refine general_weighted_missing_support_small rules hQ ?_ hA.1 ?_ (by omega)
      (by omega) hsize B
    · intro i
      unfold oneDoubleWeight
      split <;> omega
    · omega
  have eq : t = u :=
    le_antisymm (oneDouble_residue_at_most h hQ rules hV hsize small) ht
  have hsize' : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u := by simpa [eq] using hsize
  have hV' : Fintype.card V = (Fintype.card I + 2)*u := by
    rw [hsize',oneDoubleWeight_sum]
    ring
  have low (B : (missingGraph A).ConnectedComponent) : u ≤ (weightedMissingBlock B).card := by
    rw [weightedMissingBlock_card]
    exact general_weighted_component_lower rules hsize' B
  refine ⟨eq,fun B => ?_⟩
  apply le_antisymm ?_ (low B)
  by_contra hn
  have light (D : (missingGraph A).ConnectedComponent) (ne : D ≠ B) :
      (weightedMissingBlock D).card = u := by
    apply le_antisymm ?_ (low D)
    by_contra no
    exact ne (oneDouble_at_most_one_big h hQ rules hV small (B := D) (D := B) (by omega) (by omega))
  have big := oneDouble_big_size hV' small B (by omega) light
  exact oneDouble_big_impossible h hQ hp hq hu rules hV hsize' B big light

omit [DecidableEq I] in
theorem general_weighted_independent_blocks
    (rules : GeneralWeightedCoreRules A Q w)
    (hsize : Fintype.card V = (∑ i, w i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u)
    {B : (missingGraph A).ConnectedComponent} {x y : V}
    (hx : x ∈ weightedMissingBlock B) (hy : y ∈ weightedMissingBlock B) : ¬ Adj A x y := by
  classical
  obtain ⟨D,hxD⟩ := rules.avoid x
  have eq : D.carrierᶜ = weightedMissingBlock B := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact (weightedMissingBlock_mem B z).mpr
        ((general_weighted_omit_same_component rules D (Finset.mem_compl.mp hz) hxD).trans
          ((weightedMissingBlock_mem B x).mp hx))
    · rw [all,Finset.card_compl,D.carrier_size,hsize]
      omega
  rw [← eq] at hy
  exact rules.outside D x hxD y (Finset.mem_compl.mp hy)

omit [Fintype V] [DecidableEq V] in
theorem weighted_distinct_blocks_adj {x y : V}
    (ne : (missingGraph A).connectedComponentMk x ≠ (missingGraph A).connectedComponentMk y) :
    Adj A x y := by
  by_contra h
  have xy : x ≠ y := fun e => ne (congrArg (missingGraph A).connectedComponentMk e)
  exact ne (SimpleGraph.ConnectedComponent.sound
    (show (missingGraph A).Adj x y from ⟨xy,h⟩).reachable)

theorem oriented_arcs_symmetric_count (hA : Oriented A) :
    (arcs (Adj A)).card = 2*(arcs A).card := by
  classical
  let swap : (V×V) ↪ (V×V) := ⟨Prod.swap,Prod.swap_injective⟩
  have rev (p : V×V) : p ∈ (arcs A).map swap ↔ A p.2 p.1 := by
    rcases p with ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,h',e⟩ := Finset.mem_map.mp h
      change (b,a) = (x,y) at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact mem_arcs.mp h'
    · intro h
      exact Finset.mem_map.mpr ⟨(y,x),mem_arcs.mpr h,rfl⟩
  have eq : arcs (Adj A) = arcs A ∪ (arcs A).map swap := by
    ext p
    rw [mem_arcs,Finset.mem_union,rev,mem_arcs]
    rfl
  have dis : Disjoint (arcs A) ((arcs A).map swap) := by
    rw [Finset.disjoint_left]
    intro p hp hrev
    exact hA.2 p.1 p.2 (mem_arcs.mp hp) ((rev p).mp hrev)
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_map]
  omega

theorem distinct_arcs_count (J : Type*) [Fintype J] [DecidableEq J] :
    (arcs (fun x y : J => x ≠ y)).card = 2*(Fintype.card J).choose 2 := by
  classical
  let e := Fintype.equivFin J
  let T (a b : J) : Prop := e a < e b
  have ht : Tournament T := by
    refine ⟨⟨fun _ h => lt_irrefl _ h,fun _ _ h h' => (not_lt_of_ge h.le) h'⟩,?_⟩
    intro x y he
    exact lt_or_gt_of_ne (fun h => he (e.injective h))
  have eq : arcs (fun x y : J => x ≠ y) = arcs (Adj T) := by
    ext p
    rw [mem_arcs,mem_arcs]
    exact ⟨ht.2 _ _,fun h e =>
      h.elim (fun h => ht.1.1 _ (e ▸ h)) (fun h => ht.1.1 _ (e ▸ h))⟩
  rw [eq,oriented_arcs_symmetric_count ht.1,tournament_arcs ht]

omit [DecidableEq I] in
theorem general_weighted_uniform_block_arcs (hA : Oriented A)
    (rules : GeneralWeightedCoreRules A Q w)
    (hsize : Fintype.card V = (∑ i, w i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u) :
    (arcs A).card = ((Fintype.card (missingGraph A).ConnectedComponent).choose 2)*u^2 := by
  classical
  let J := (missingGraph A).ConnectedComponent
  let f := (missingGraph A).connectedComponentMk
  have ff (B : J) : (Finset.univ.filter (fun x => f x = B)).card = u := all B
  have adj (x y : V) : Adj A x y ↔ f x ≠ f y := by
    constructor
    · intro h eq
      have hx : x ∈ weightedMissingBlock (f x) := (weightedMissingBlock_mem _ _).mpr rfl
      have hy : y ∈ weightedMissingBlock (f x) := (weightedMissingBlock_mem _ _).mpr eq.symm
      exact general_weighted_independent_blocks rules hsize all hx hy h
    · exact weighted_distinct_blocks_adj
  have e := quotient_count (A := Adj A) (R := fun B D : J => B ≠ D) f adj ff
  rw [oriented_arcs_symmetric_count hA,distinct_arcs_count] at e
  apply Nat.mul_left_cancel (n := 2) (by decide)
  rw [e,Nat.mul_assoc,pow_two]

theorem oneDouble_literal_core_count_of_lower_residue (h : I) (hQ : Complete Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 0 < u) (hA : Oriented A)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + t) (ht : u ≤ t) :
    (arcs A).card = (Fintype.card I+2).choose 2*u^2 := by
  classical
  obtain ⟨ht',all⟩ := oneDouble_equal_blocks_of_residue h hQ hp hq hu hA rules hsize ht
  subst t
  have gc := general_weighted_uniform_block_arcs hA rules hsize all
  have sum := weightedMissingBlock_sum (A := A)
  simp_rw [all] at sum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  have hV : Fintype.card V = (Fintype.card I+2)*u := by
    rw [hsize,oneDoubleWeight_sum]
    ring
  have eq : Fintype.card (missingGraph A).ConnectedComponent = Fintype.card I+2 :=
    Nat.mul_right_cancel hu (sum.trans hV)
  exact gc.trans (by rw [eq])

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

private theorem oneDouble_short_replacement (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hm : MixedIncidence Q) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (C D : WeightedCopy A Q (oneDoubleWeight h u))
    (small : C.carrierᶜ.card < u) {i : I} {b : V}
    (bi : b ∈ C.part i) (bD : b ∉ D.carrier) :
    ∀ k, k ≠ i → ∀ {v x : V},
      v ∈ D.carrier → v ∉ C.carrier → x ∈ C.part k → (A v x ↔ Q i k) ∧ (A x v ↔ Q k i) := by
  classical
  let : Nonempty I := ⟨h⟩
  let m := (C.carrier \ D.carrier).card
  have lab : (D.carrier \ C.carrier) ⊆ C.carrierᶜ :=
    fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have sm : m < u := by
    have cap := (Finset.card_le_card lab).trans_lt small
    rw [← C.difference_card_eq D] at cap
    exact cap
  have nz : 0 < m := Finset.card_pos.mpr
    ⟨b,Finset.mem_sdiff.mpr ⟨C.part_subset i bi,bD⟩⟩
  have low (j : I) : u ≤ oneDoubleWeight h u j := by
    unfold oneDoubleWeight
    split <;> omega
  have sC (j : I) : C.Survives (C.carrier ∩ D.carrier) j := by
    by_contra hn
    have sub : C.part j ⊆ C.carrier \ D.carrier := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨C.part_subset j hx,?_⟩
      intro hd
      exact hn ⟨x,Finset.mem_inter.mpr ⟨C.part_subset j hx,hd⟩,hx⟩
    have lc := Finset.card_le_card sub
    rw [C.size] at lc
    exact (not_le_of_gt sm) ((low j).trans lc)
  have sD (j : I) : D.Survives (C.carrier ∩ D.carrier) j := by
    by_contra hn
    have sub : D.part j ⊆ D.carrier \ C.carrier := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨D.part_subset j hx,?_⟩
      intro hc
      exact hn ⟨x,Finset.mem_inter.mpr ⟨hc,D.part_subset j hx⟩,hx⟩
    have lc := Finset.card_le_card sub
    rw [D.size,← C.difference_card_eq D] at lc
    exact (not_le_of_gt sm) ((low j).trans lc)
  obtain ⟨e,i',j,hArc,lost,gained,bal⟩ :=
    C.overlap_equiv_weight_balance D hQ hp hm (rules.outside C) (rules.outside D) sC sD
  have ii : i' = i := C.unique_part (lost (Finset.mem_sdiff.mpr ⟨C.part_subset i bi,bD⟩)) bi
  subst i'
  have wt (k : I) : oneDoubleWeight h u k = oneDoubleWeight h u (e k) := by
    have eq := (bal k).2
    change oneDoubleWeight h u k + (if e k = j then m else 0) =
      oneDoubleWeight h u (e k) + (if k = i then m else 0) at eq
    have ws (a : I) : oneDoubleWeight h u a = u ∨ oneDoubleWeight h u a = 2*u := by
      unfold oneDoubleWeight
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have gained_le : (if e k=j then m else 0) ≤ m := by split <;> omega
    have lost_le : (if k=i then m else 0) ≤ m := by split <;> omega
    rcases ws k with h₁|h₁ <;> rcases ws (e k) with h₂|h₂ <;>
      rw [h₁,h₂] at eq ⊢ <;> omega
  have ej : e i = j := by
    have ef := (bal i).2
    change oneDoubleWeight h u i + (if e i=j then m else 0) =
      oneDoubleWeight h u (e i) + (if i=i then m else 0) at ef
    by_contra hn
    simp [hn,← wt i] at ef
    omega
  intro k ne v x vD vC xk
  have xD : x ∈ D.carrier :=
    C.weighted_keep_of_concentration D lost ne xk
  have xpart : x ∈ D.part (e k) :=
    (Finset.mem_inter.mp ((bal k).1 ▸ Finset.mem_inter.mpr ⟨xk,xD⟩)).1
  have vpart : v ∈ D.part (e i) := by
    rw [ej]
    exact gained (Finset.mem_sdiff.mpr ⟨vD,vC⟩)
  have diff : e k ≠ e i := fun h => ne (e.injective h)
  exact ⟨(D.cross _ _ diff.symm _ vpart _ xpart).trans (hArc _ _ ne.symm).symm,
    (D.cross _ _ diff _ xpart _ vpart).trans (hArc _ _ ne).symm⟩

theorem oneDouble_residue_at_least (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (C : WeightedCopy A Q (oneDoubleWeight h u)) : u ≤ C.carrierᶜ.card := by
  classical
  by_contra hn
  have small : C.carrierᶜ.card < u := by omega
  have some_part (j : I) : (C.part j).Nonempty := by
    apply Finset.card_pos.mp
    rw [C.size,oneDoubleWeight]
    split <;> omega
  have included (D : WeightedCopy A Q (oneDoubleWeight h u)) {b v : V}
      (hb : b ∉ D.carrier) (e : Adj A v b) : v ∈ D.carrier := by
    by_contra hn
    exact rules.outside D v hn b hb e
  obtain ⟨a,ha⟩ := some_part h
  obtain ⟨D₀,haD⟩ := rules.avoid a
  have ht : 0 < (C.carrier \ D₀.carrier).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_sdiff.mpr ⟨C.part_subset h ha,haD⟩⟩
  rw [C.difference_card_eq D₀] at ht
  obtain ⟨v,hv⟩ := Finset.card_pos.mp ht
  have vC := (Finset.mem_sdiff.mp hv).2
  obtain ⟨b,e⟩ := rules.active v
  obtain ⟨i,bi⟩ := C.mem_carrier.mp (included C vC e.symm)
  obtain ⟨D,bD⟩ := rules.avoid b
  have vD := included D bD e
  have P := oneDouble_short_replacement h hQ hp (prime_mixed hp hq) hu rules C D small bi bD
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card I)
  obtain ⟨j,ji⟩ := exists_ne i
  obtain ⟨c,hc⟩ := some_part j
  obtain ⟨in₁,out₁⟩ := P j ji vD vC hc
  have vc : Adj A v c := by
    rcases hQ i j ji.symm with f|f
    · exact Or.inl (in₁.mpr f)
    · exact Or.inr (out₁.mpr f)
  obtain ⟨E,cE⟩ := rules.avoid c
  have vE := included E cE vc
  have R := oneDouble_short_replacement h hQ hp (prime_mixed hp hq) hu rules C E small hc cE
  obtain ⟨k,ki,kj,kn⟩ := general_weighted_prime_separates_pair hp hq ji.symm
  obtain ⟨x,hx⟩ := some_part k
  exact kn ((P k ki vD vC hx).2.symm.trans (R k kj vE vC hx).2)

theorem oneDouble_literal_core_count (h : I) (hQ : Complete Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 0 < u) (hA : Oriented A)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (C : WeightedCopy A Q (oneDoubleWeight h u)) :
    (arcs A).card = (Fintype.card I+2).choose 2*u^2 := by
  have hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + C.carrierᶜ.card := by
    have e := Finset.card_add_card_compl C.carrier
    rwa [C.carrier_size,eq_comm] at e
  exact oneDouble_literal_core_count_of_lower_residue h hQ hp hq hu hA rules hsize
    (oneDouble_residue_at_least h hQ hp hq hu rules C)

end OrientedBlowup
