module

public import problems.oriented_weighted_triangle_saturation.lean.overlap_rotation

/-! Alignment of positively weighted copies of a prime tournament. -/

@[expose] public section

namespace OrientedBlowup

variable {V I J : Type*}

theorem Partition.refine_fibre [Nontrivial J] {A : V → V → Prop}
    {Q : I → I → Prop} {R : J → J → Prop} (P : Partition A Q) (S : Partition A R)
    (hp : IsPrime Q) (hm : MixedIncidence Q) {x y : V} (e : S.label x = S.label y) :
    P.label x = P.label y := by
  obtain ⟨j,hj⟩ := exists_ne (S.label x)
  obtain ⟨z,hz⟩ := S.onto j
  have proper : ∃ z, z ∉ ({v | S.label v = S.label x} : Set V) :=
    ⟨z,fun h => hj (hz.symm.trans h)⟩
  exact (module_one_fibre P hp hm (fibre_module S _) proper)
    (show P.label x ∈ P.label '' {v | S.label v = S.label x} from ⟨x,rfl,rfl⟩)
    (show P.label y ∈ P.label '' {v | S.label v = S.label x} from ⟨y,e.symm,rfl⟩)

theorem Partition.refinement_card [Fintype I] [Fintype J] [Nontrivial J]
    {A : V → V → Prop} {Q : I → I → Prop} {R : J → J → Prop}
    (P : Partition A Q) (S : Partition A R) (hp : IsPrime Q) (hm : MixedIncidence Q) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  let f (j : J) := P.label (Classical.choose (S.onto j))
  have onto : Function.Surjective f := by
    intro i
    obtain ⟨x,rfl⟩ := P.onto i
    exact ⟨S.label x, P.refine_fibre S hp hm (Classical.choose_spec (S.onto (S.label x)))⟩
  exact Fintype.card_le_of_surjective f onto

theorem Partition.label_equiv_of_iff {A : V → V → Prop} {Q : I → I → Prop} {R : J → J → Prop}
    (P : Partition A Q) (S : Partition A R)
    (eq : ∀ x y, P.label x = P.label y ↔ S.label x = S.label y) :
    ∃ e : I ≃ J, (∀ x, e (P.label x) = S.label x) ∧
      ∀ i j, i ≠ j → (Q i j ↔ R (e i) (e j)) := by
  classical
  let f (i : I) := S.label (Classical.choose (P.onto i))
  have h (x : V) : f (P.label x) = S.label x :=
    (eq _ _).mp (Classical.choose_spec (P.onto (P.label x)))
  have inv : Function.Injective f := by
    intro i j e
    obtain ⟨x,rfl⟩ := P.onto i
    obtain ⟨y,rfl⟩ := P.onto j
    rw [h,h] at e
    exact (eq x y).mpr e
  have onto : Function.Surjective f := by
    intro i
    obtain ⟨x,rfl⟩ := S.onto i
    exact ⟨P.label x,h x⟩
  let e := Equiv.ofBijective f ⟨inv,onto⟩
  refine ⟨e,h,?_⟩
  intro i j ne
  obtain ⟨x,rfl⟩ := P.onto i
  obtain ⟨y,rfl⟩ := P.onto j
  change Q (P.label x) (P.label y) ↔ R (f (P.label x)) (f (P.label y))
  rw [h x,h y]
  exact (P.cross x y ne).symm.trans (S.cross x y (fun he => ne ((eq x y).mpr he)))

/-- A tournament automorphism supported on at most two points is trivial. -/
theorem tournament_aut_eq_id_of_support_two {Q : I → I → Prop} (hQ : Tournament Q)
    (e : I ≃ I) (he : ∀ i j, i ≠ j → (Q i j ↔ Q (e i) (e j)))
    {i j : I} (fix : ∀ k, k ≠ i → e k ≠ j → e k = k) : ∀ k, e k = k := by
  classical
  let l := e.symm j
  have hz : ∀ k, k ≠ i → k ≠ l → e k = k :=
    fun k ki kl => fix k ki (fun h => kl (e.injective (h.trans (e.apply_symm_apply j).symm)))
  by_contra hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  have h_a : a = i ∨ a = l := by
    by_contra h
    push Not at h
    exact ha (hz a h.1 h.2)
  have h_e : e a = i ∨ e a = l := by
    by_contra h
    push Not at h
    exact ha (e.injective (hz (e a) h.1 h.2))
  have h_ee : e (e a) = a := by
    by_contra n
    have hh : e (e a) = i ∨ e (e a) = l := by
      by_contra h
      push Not at h
      have eq := hz (e (e a)) h.1 h.2
      exact ha (e.injective (e.injective eq))
    rcases h_a with e₁ | e₁ <;> rcases h_e with e₂ | e₂ <;> rcases hh with e₃ | e₃
    all_goals first
      | exact ha (e₂.trans e₁.symm)
      | exact n (e₃.trans e₁.symm)
      | exact ha (e.injective (e₂.trans e₃.symm)).symm
  have er := he a (e a) ha.symm
  rw [h_ee] at er
  rcases hQ.2 a (e a) ha.symm with h | h
  · exact hQ.1.2 _ _ h (er.mp h)
  · exact hQ.1.2 _ _ h (er.mpr h)

namespace WeightedCopy

variable [DecidableEq V] [Fintype I] [DecidableEq I] {A : V → V → Prop}
variable {Q : I → I → Prop} {w : I → ℕ}

omit [DecidableEq I] in
theorem weighted_keep_of_concentration (C D : WeightedCopy A Q w) {i j : I}
    (h : C.carrier \ D.carrier ⊆ C.part i) (hji : j ≠ i) : C.part j ⊆ D.carrier := by
  intro x hx
  by_contra hn
  exact hji (C.unique_part hx (h (Finset.mem_sdiff.mpr ⟨C.part_subset j hx,hn⟩)))

omit [DecidableEq I] in
theorem weighted_difference_eq_missing (C D : WeightedCopy A Q w) {i : I}
    (h : C.carrier \ D.carrier ⊆ C.part i)
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i) :
    C.carrier \ D.carrier = C.part i := by
  refine Finset.Subset.antisymm h (fun x hx => ?_)
  exact Finset.mem_sdiff.mpr ⟨C.part_subset i hx,
    fun hn => hi ⟨x,Finset.mem_inter.mpr ⟨C.part_subset i hx,hn⟩,hx⟩⟩

theorem deleted_card_size (i : I) : Fintype.card {k : I // k ≠ i} = Fintype.card I - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase i) (by simp)]
  simp

/-- Label a retained support known to miss exactly one label. -/
noncomputable def deletedPartitionOn (C : WeightedCopy A Q w) (S : Finset V)
    (hS : S ⊆ C.carrier) {i : I} (miss : ¬ C.Survives S i)
    (keep : ∀ k, k ≠ i → C.Survives S k) :
    Partition (fun x y : ↥S => A x.1 y.1) (fun u v : {k : I // k ≠ i} => Q u.1 v.1) where
  label x := ⟨C.indexOn S hS x, fun e => miss ⟨x.1,x.2,e ▸ C.indexOn_mem S hS x⟩⟩
  onto j := by
    obtain ⟨x,hx,hj⟩ := keep j.1 j.2
    exact ⟨⟨x,hx⟩,Subtype.ext (C.unique_part (C.indexOn_mem S hS ⟨x,hx⟩) hj)⟩
  cross x y e := C.cross _ _ (fun h => e (Subtype.ext h))
    x.1 (C.indexOn_mem S hS x) y.1 (C.indexOn_mem S hS y)

theorem survives_all_other_of_prime (C D : WeightedCopy A Q w)
    (hp : IsPrime Q) (hm : MixedIncidence Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) {j : I} (hn : D.carrier \ C.carrier ⊆ D.part j)
    (sC : ∀ k, C.Survives (C.carrier ∩ D.carrier) k) :
    ∀ k, D.Survives (C.carrier ∩ D.carrier) k := by
  classical
  let H := C.carrier ∩ D.carrier
  have other (k : I) (ne : k ≠ j) : D.Survives H k := by
    simpa only [H,Finset.inter_comm] using D.survives_of_diff_one_part C hw hn ne
  intro k
  by_cases e : k = j
  · subst k
    by_contra not
    let P := C.partitionOn H Finset.inter_subset_left sC
    let D' := D.deletedPartitionOn H Finset.inter_subset_right not other
    have hd := deleted_card_size j
    let : Nontrivial {k : I // k ≠ j} :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have h := P.refinement_card D' hp hm
    omega
  · exact other k e

end WeightedCopy
end OrientedBlowup

#print axioms OrientedBlowup.Partition.label_equiv_of_iff
#print axioms OrientedBlowup.tournament_aut_eq_id_of_support_two
#print axioms OrientedBlowup.WeightedCopy.survives_all_other_of_prime


namespace OrientedBlowup.WeightedCopy

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

structure AlignedAt (C D : WeightedCopy A Q w) (i : I) where
  lost : C.carrier \ D.carrier ⊆ C.part i
  gained : D.carrier \ C.carrier ⊆ D.part i
  kept : ∀ k, k ≠ i → C.part k = D.part k

omit [DecidableEq I] in
theorem AlignedAt.directions {C D : WeightedCopy A Q w} {i k : I}
    (P : AlignedAt C D i) (ne : k ≠ i) {v x : V}
    (hvD : v ∈ D.carrier) (hvC : v ∉ C.carrier) (hx : x ∈ C.part k) :
    (A v x ↔ Q i k) ∧ (A x v ↔ Q k i) := by
  have vD := P.gained (Finset.mem_sdiff.mpr ⟨hvD,hvC⟩)
  have xD := P.kept k ne ▸ hx
  exact ⟨D.cross _ _ ne.symm v vD x xD, D.cross _ _ ne x xD v vD⟩

omit [DecidableEq I] in
theorem intersection_eq_of_index_transfer (C D : WeightedCopy A Q w) (e : I → I)
    (inj : Function.Injective e)
    (h : ∀ x : ↥(C.carrier ∩ D.carrier),
      e (C.indexOn _ Finset.inter_subset_left x) = D.indexOn _ Finset.inter_subset_right x)
    (k : I) : C.part k ∩ D.carrier = D.part (e k) ∩ C.carrier := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · intro ⟨hx, hd⟩
    have hc := C.part_subset k hx
    let a : ↥(C.carrier ∩ D.carrier) := ⟨x,Finset.mem_inter.mpr ⟨hc,hd⟩⟩
    have eq := C.unique_part (C.indexOn_mem _ Finset.inter_subset_left a) hx
    have y := D.indexOn_mem _ Finset.inter_subset_right a
    exact ⟨(eq ▸ (h a).symm ▸ y),hc⟩
  · intro ⟨hx, hc⟩
    have hd := D.part_subset _ hx
    let a : ↥(C.carrier ∩ D.carrier) := ⟨x,Finset.mem_inter.mpr ⟨hc,hd⟩⟩
    have eq := D.unique_part (D.indexOn_mem _ Finset.inter_subset_right a) hx
    have ex := inj ((h a).trans eq)
    exact ⟨ex ▸ C.indexOn_mem _ Finset.inter_subset_left a,hd⟩

theorem aligned_at_of_full_overlap (C D : WeightedCopy A Q w)
    (hQ : Tournament Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    (distinct : Function.Injective w)
    (sC : ∀ k, C.Survives (C.carrier ∩ D.carrier) k)
    (sD : ∀ k, D.Survives (C.carrier ∩ D.carrier) k)
    {i j : I} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gained : D.carrier \ C.carrier ⊆ D.part j)
    (ht : 0 < (C.carrier \ D.carrier).card) : Nonempty (AlignedAt C D i) := by
  classical
  let S := C.carrier ∩ D.carrier
  let P := C.partitionOn S Finset.inter_subset_left sC
  let R := D.partitionOn S Finset.inter_subset_right sD
  obtain ⟨e,he,eArc⟩ := P.label_equiv_of_iff R
    (fun x y => partition_rigid P R hp hm)
  have agree (k : I) : C.part k ∩ D.carrier = D.part (e k) ∩ C.carrier :=
    C.intersection_eq_of_index_transfer D e e.injective he k
  have eid : ∀ k, e k = k := by
    refine tournament_aut_eq_id_of_support_two hQ e eArc (i := i) (j := j) ?_
    intro k ki ekj
    have a := C.weighted_keep_of_concentration D lost ki
    have b := D.weighted_keep_of_concentration C gained ekj
    have ep : C.part k = D.part (e k) := by
      simpa only [Finset.inter_eq_left.mpr a,Finset.inter_eq_left.mpr b] using agree k
    exact distinct ((D.size (e k)).symm.trans ((congrArg Finset.card ep).symm.trans (C.size k)))
  have align (k : I) : C.part k ∩ D.carrier = D.part k ∩ C.carrier := by simpa only [eid k] using agree k
  have nij : i = j := by
    by_contra ne
    have ca := Finset.card_sdiff_add_card_inter (C.part i) D.carrier
    have da := Finset.card_sdiff_add_card_inter (D.part i) C.carrier
    rw [C.part_difference_card D lost, C.size, align i] at ca
    rw [D.part_difference_card C gained, D.size] at da
    simp only [eq_self,ite_true] at ca
    simp only [ne,ite_false,Nat.zero_add] at da
    omega
  subst j
  refine ⟨⟨lost,gained,fun k h => ?_⟩⟩
  simpa only [Finset.inter_eq_left.mpr (C.weighted_keep_of_concentration D lost h),
    Finset.inter_eq_left.mpr (D.weighted_keep_of_concentration C gained h)] using align k

/-- If the entire old class i is lost, equal positive distinct weights force
the same entire class to be newly added. The surviving card's primality,
rather than primality of all deleted cards, suffices here. -/
theorem aligned_at_of_whole_loss (C D : WeightedCopy A Q w)
    (distinct : Function.Injective w) (hw : ∀ k, 0 < w k)
    {i j : I} (hp : IsPrime (fun u v : {k : I // k ≠ i} => Q u.1 v.1))
    (hcard : 3 ≤ Fintype.card {k : I // k ≠ i}) (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gained : D.carrier \ C.carrier ⊆ D.part j)
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i)
    (hj : ¬ D.Survives (C.carrier ∩ D.carrier) j) : Nonempty (AlignedAt C D i) := by
  classical
  have eqC := C.weighted_difference_eq_missing D lost hi
  have eqD := D.weighted_difference_eq_missing C gained
    (by simpa only [Finset.inter_comm] using hj)
  have hw_eq := C.difference_card_eq D
  rw [eqC,eqD,C.size,D.size] at hw_eq
  have e := distinct hw_eq
  subst j
  let S := C.carrier ∩ D.carrier
  have Ckeep (k : I) (hn : k ≠ i) : C.Survives S k :=
    C.survives_of_diff_one_part D hw lost hn
  have Dkeep (k : I) (hn : k ≠ i) : D.Survives S k := by
    simpa only [S,Finset.inter_comm] using D.survives_of_diff_one_part C hw gained hn
  let P := C.deletedPartitionOn S Finset.inter_subset_left hi Ckeep
  let R := D.deletedPartitionOn S Finset.inter_subset_right hj Dkeep
  have hm := prime_mixed hp hcard
  obtain ⟨e, he, _⟩ := P.label_equiv_of_iff R (fun x y => partition_rigid P R hp hm)
  have part (k : {k : I // k ≠ i}) : C.part k.1 = D.part (e k).1 := by
    ext x
    constructor
    · intro hx
      have hc := C.part_subset k.1 hx
      have hd := C.weighted_keep_of_concentration D lost k.2 hx
      let a : ↥S := ⟨x,Finset.mem_inter.mpr ⟨hc,hd⟩⟩
      have e1 : P.label a = k := Subtype.ext (C.unique_part (C.indexOn_mem _ Finset.inter_subset_left a) hx)
      have e2 : (R.label a).1 = (e k).1 := congrArg Subtype.val ((he a).symm.trans (congrArg e e1))
      exact e2 ▸ D.indexOn_mem _ Finset.inter_subset_right a
    · intro hx
      have hd := D.part_subset (e k).1 hx
      have hc := D.weighted_keep_of_concentration C gained (e k).2 hx
      let a : ↥S := ⟨x,Finset.mem_inter.mpr ⟨hc,hd⟩⟩
      have e1 : R.label a = e k := Subtype.ext (D.unique_part (D.indexOn_mem _ Finset.inter_subset_right a) hx)
      have e2 : (P.label a).1 = k.1 := congrArg Subtype.val (e.injective ((he a).trans e1))
      exact e2 ▸ C.indexOn_mem _ Finset.inter_subset_left a
  refine ⟨⟨lost,gained,fun k hn => ?_⟩⟩
  let a : {k : I // k ≠ i} := ⟨k,hn⟩
  have e' : k = (e a).1 := distinct (by
    have c := congrArg Finset.card (part a)
    rwa [C.size,D.size] at c)
  exact (part a).trans (congrArg D.part e').symm

/-- Alignment when the one class known to lose a vertex has prime deletion
card. No assumption is placed on any other deletion card. -/
theorem aligned_at_of_good_deletion (C D : WeightedCopy A Q w)
    (hQ : Tournament Q) (hp : IsPrime Q) (hq : 4 ≤ Fintype.card I)
    (hw : ∀ k, 0 < w k) (distinct : Function.Injective w)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    {i : I} (hpdel : IsPrime (fun u v : {k : I // k ≠ i} => Q u.1 v.1))
    {b : V} (hb : b ∈ C.part i) (hbD : b ∉ D.carrier) :
    Nonempty (AlignedAt C D i) := by
  classical
  let : Nonempty I := ⟨i⟩
  have hc : b ∈ C.carrier \ D.carrier := Finset.mem_sdiff.mpr ⟨C.part_subset i hb,hbD⟩
  have ht := Finset.card_pos.mpr (show (C.carrier \ D.carrier).Nonempty from ⟨b,hc⟩)
  obtain ⟨k,j,hl,hg,_⟩ := C.differences_one_part D hC hD hQ.2
  have he := C.unique_part hb (hl hc)
  subst k
  have hm := prime_mixed hp (by omega : 3 ≤ Fintype.card I)
  have allC (hn : C.Survives (C.carrier ∩ D.carrier) i) :
      ∀ k, C.Survives (C.carrier ∩ D.carrier) k := fun k =>
    if h : k=i then h.symm ▸ hn else C.survives_of_diff_one_part D hw hl h
  have allD (hn : D.Survives (C.carrier ∩ D.carrier) j) :
      ∀ k, D.Survives (C.carrier ∩ D.carrier) k := by
    intro k
    by_cases h : k=j
    · exact h.symm ▸ hn
    · simpa only [Finset.inter_comm] using D.survives_of_diff_one_part C hw hg h
  by_cases hn : C.Survives (C.carrier ∩ D.carrier) i
  · exact C.aligned_at_of_full_overlap D hQ hp hm distinct (allC hn)
      (C.survives_all_other_of_prime D hp hm (by omega) hw hg (allC hn)) hl hg ht
  · have hnot : ¬ D.Survives (C.carrier ∩ D.carrier) j := by
      intro contra
      have h := D.survives_all_other_of_prime C hp hm (by omega) hw hl
        (by simpa only [Finset.inter_comm] using allD contra)
      exact hn (by simpa only [Finset.inter_comm] using h i)
    have hcard : ∀ k : I, 3 ≤ Fintype.card {l : I // l ≠ k} := by
      intro k
      rw [deleted_card_size]
      omega
    exact C.aligned_at_of_whole_loss D distinct hw hpdel (hcard i) hl hg hn hnot

end OrientedBlowup.WeightedCopy

#print axioms OrientedBlowup.WeightedCopy.aligned_at_of_good_deletion

-- Replay after Alignment.
namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

theorem prime_separates_two_indices (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) {i j : I} (ne : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ ¬ (Q i k ↔ Q j k) := by
  classical
  by_contra hn
  push Not at hn
  let M : Set I := {i,j}
  have mod : IsModule Q M := by
    intro k hk a ha b hb
    have ki : k ≠ i := fun e => hk (e.symm ▸ (Or.inl rfl : i ∈ M))
    have kj : k ≠ j := fun e => hk (e.symm ▸ (Or.inr rfl : j ∈ M))
    have pair := hn k ki kj
    have dual (l : I) (hn : l ≠ k) : Q k l ↔ ¬ Q l k :=
      ⟨hQ.1.2 k l,fun he => (hQ.2 k l hn.symm).resolve_right he⟩
    have back := (dual i ki.symm).trans ((not_congr pair).trans (dual j kj.symm).symm)
    change a = i ∨ a = j at ha
    change b = i ∨ b = j at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Iff.rfl
    · exact back
    · exact back.symm
    · exact Iff.rfl
  rcases hp M mod with sub | all
  · exact ne (sub (show i ∈ M from Or.inl rfl) (show j ∈ M from Or.inr rfl))
  · have eq : ({i,j} : Finset I) = Finset.univ := by
      ext k
      simp only [Finset.mem_univ,iff_true]
      have h : k ∈ M := all.symm ▸ Set.mem_univ k
      exact Finset.mem_insert.mpr (h.imp id Finset.mem_singleton.mpr)
    have c := congrArg Finset.card eq
    simp [ne] at c
    omega

omit [DecidableEq I] in
theorem WeightedCopy.two_neighbors_weighted_base (C : WeightedCopy A Q w)
    (hQ : Complete Q) (hq : 3 ≤ Fintype.card I) (hw : ∀ i, 0 < w i)
    {x : V} (hx : x ∈ C.carrier) : ∃ y z, y ≠ z ∧ Adj A x y ∧ Adj A x z := by
  classical
  obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
  have card : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp card
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw k : 0 < (C.part k).card)
  have adj (l : I) (ne : l ≠ i) (a : V) (ha : a ∈ C.part l) : Adj A x a := by
    rcases hQ i l ne.symm with h | h
    · exact Or.inl ((C.cross _ _ ne.symm x hi a ha).mpr h)
    · exact Or.inr ((C.cross _ _ ne a ha x hi).mpr h)
  exact ⟨y,z,fun e => jk (C.unique_part hy (e.symm ▸ hz)),
    adj j (Finset.mem_erase.mp hj).1 y hy,adj k (Finset.mem_erase.mp hk).1 z hz⟩

def PrimeDeletedCard (Q : I → I → Prop) (i : I) : Prop :=
  IsPrime (fun u v : {k : I // k ≠ i} => Q u.1 v.1)

def WeightedBasePlusCopy (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ) : Prop :=
  ∃ C : WeightedCopy A Q w, ∃ u v, A u v ∧ u ∉ C.carrier ∧ v ∉ C.carrier

def WeightedBaseLiteralSat (A : V → V → Prop) (Q : I → I → Prop) (w : I → ℕ) : Prop :=
  ¬ WeightedBasePlusCopy A Q w ∧
    ∀ a b, a ≠ b → ¬ Adj A a b → WeightedBasePlusCopy (Insert A a b) Q w

omit [DecidableEq I] in
theorem weighted_base_insert_old_copy (hQ : Complete Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (h : WeightedBaseLiteralSat A Q w)
    {a b : V} (hn : a ≠ b) (ha : Isolated A a) :
    ∃ C : WeightedCopy A Q w, a ∉ C.carrier ∧ b ∉ C.carrier := by
  obtain ⟨C,u,v,huv,hu,hv⟩ := h.2 a b hn (ha b)
  have han : a ∉ C.carrier := by
    intro hac
    obtain ⟨y,z,hyz,hy,hz⟩ := C.two_neighbors_weighted_base hQ hq hw hac
    have only (q : V) (hq : Adj (Insert A a b) a q) : q = b := by
      rcases hq with (h'|⟨_,h'⟩)|(h'|⟨_,h'⟩)
      · exact (ha q (Or.inl h')).elim
      · exact h'
      · exact (ha q (Or.inr h')).elim
      · exact (hn h').elim
    exact hyz ((only y hy).trans (only z hz).symm)
  let D : WeightedCopy A Q w :=
    ⟨C.part,C.size,C.disjoint,fun i j e x hx y hy =>
      ⟨fun h => (C.cross i j e x hx y hy).mp (Or.inl h),
       fun h => ((C.cross i j e x hx y hy).mpr h).elim id
        (fun h => (han (h.1 ▸ C.mem_carrier.mpr ⟨i,hx⟩)).elim)⟩⟩
  rcases huv with h'|⟨rfl,rfl⟩
  · exact (h.1 ⟨D,u,v,h',hu,hv⟩).elim
  · exact ⟨D,han,hv⟩

/-- Two good deletion labels suffice. There is no assumption on the other
one-vertex-deleted tournaments. -/
theorem weighted_distinct_two_good_no_two_isolates
    (hQ : Tournament Q) (hp : IsPrime Q) (hq : 4 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (distinct : Function.Injective w)
    {i j : I} (ij : i ≠ j) (goodi : PrimeDeletedCard Q i) (goodj : PrimeDeletedCard Q j)
    (sat : WeightedBaseLiteralSat A Q w) {a b : V} (ab : a ≠ b)
    (ha : Isolated A a) (_hb : Isolated A b) : False := by
  classical
  have h3 : 3 ≤ Fintype.card I := by omega
  obtain ⟨C,_,_⟩ := weighted_base_insert_old_copy hQ.2 h3 hw sat ab ha
  have out (D : WeightedCopy A Q w) : D.OutsideIndependent := by
    intro x hx y hy h
    exact h.elim (fun h' => sat.1 ⟨D,x,y,h',hx,hy⟩) (fun h' => sat.1 ⟨D,y,x,h',hy,hx⟩)
  have avoid (x : V) (hx : x ∈ C.carrier) : ∃ D : WeightedCopy A Q w, x ∉ D.carrier := by
    obtain ⟨y,_,_,hy,_⟩ := C.two_neighbors_weighted_base hQ.2 h3 hw hx
    have ax : a ≠ x := fun e => ha y (e.symm ▸ hy)
    obtain ⟨D,_,hn⟩ := weighted_base_insert_old_copy hQ.2 h3 hw sat ax ha
    exact ⟨D,hn⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw i : 0 < (C.part i).card)
  obtain ⟨D,hxD⟩ := avoid x (C.part_subset i hx)
  obtain ⟨P⟩ := C.aligned_at_of_good_deletion D hQ hp hq hw distinct (out C) (out D) goodi hx hxD
  have hnonempty : (D.carrier \ C.carrier).Nonempty := by
    apply Finset.card_pos.mp
    rw [← C.difference_card_eq D]
    exact Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨C.part_subset i hx,hxD⟩⟩
  obtain ⟨v,hv⟩ := hnonempty
  obtain ⟨hvD,hvC⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
  obtain ⟨vb,bv⟩ := P.directions ij.symm hvD hvC hy
  have hAdj : Adj A v y := by
    rcases hQ.2 i j ij with h | h
    · exact Or.inl (vb.mpr h)
    · exact Or.inr (bv.mpr h)
  obtain ⟨E,hyE⟩ := avoid y (C.part_subset j hy)
  have hvE : v ∈ E.carrier := by
    by_contra hn
    exact out E v hn y hyE hAdj
  obtain ⟨R⟩ := C.aligned_at_of_good_deletion E hQ hp hq hw distinct (out C) (out E) goodj hy hyE
  obtain ⟨k,ki,kj,kn⟩ := prime_separates_two_indices hQ hp h3 ij
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw k : 0 < (C.part k).card)
  exact kn ((P.directions ki hvD hvC hz).1.symm.trans (R.directions kj hvE hvC hz).1)

theorem weighted_distinct_two_good_linear_lower [Fintype V]
    (hQ : Tournament Q) (hp : IsPrime Q) (hq : 4 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (distinct : Function.Injective w)
    {i j : I} (ij : i ≠ j) (goodi : PrimeDeletedCard Q i) (goodj : PrimeDeletedCard Q j)
    (sat : WeightedBaseLiteralSat A Q w) : Fintype.card V ≤ 2*(arcs A).card+1 := by
  by_contra hn
  obtain ⟨a,b,ab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact weighted_distinct_two_good_no_two_isolates hQ hp hq hw distinct ij goodi goodj sat ab ha hb

end OrientedBlowup

#print axioms OrientedBlowup.weighted_distinct_two_good_no_two_isolates
#print axioms OrientedBlowup.weighted_distinct_two_good_linear_lower

-- Replay after Alignment.
namespace OrientedBlowup.WeightedCopy

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

/-- The exact weighted size balance for a partial overlap. No distinctness
assumption is needed: the alignment is an automorphism of the base. -/
theorem overlap_equiv_weight_balance [Nonempty I] (C D : WeightedCopy A Q w)
    (hQ : Complete Q) (hp : IsPrime Q) (hm : MixedIncidence Q)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (sC : ∀ k, C.Survives (C.carrier ∩ D.carrier) k)
    (sD : ∀ k, D.Survives (C.carrier ∩ D.carrier) k) :
    ∃ (e : I ≃ I) (i j : I), (∀ a b, a ≠ b → (Q a b ↔ Q (e a) (e b))) ∧
      (C.carrier \ D.carrier ⊆ C.part i) ∧ (D.carrier \ C.carrier ⊆ D.part j) ∧
      ∀ k, C.part k ∩ D.carrier = D.part (e k) ∩ C.carrier ∧
        w k + (if e k = j then (C.carrier \ D.carrier).card else 0) =
        w (e k) + (if k = i then (C.carrier \ D.carrier).card else 0) := by
  classical
  let S := C.carrier ∩ D.carrier
  let P := C.partitionOn S Finset.inter_subset_left sC
  let R := D.partitionOn S Finset.inter_subset_right sD
  obtain ⟨e,he,eArc⟩ := P.label_equiv_of_iff R
    (fun x y => partition_rigid P R hp hm)
  obtain ⟨i,j,hi,hj,card⟩ := C.differences_one_part D hC hD hQ
  refine ⟨e,i,j,eArc,hi,hj,fun k => ?_⟩
  have ep := C.intersection_eq_of_index_transfer D e e.injective he k
  refine ⟨ep,?_⟩
  have left := Finset.card_sdiff_add_card_inter (C.part k) D.carrier
  have right := Finset.card_sdiff_add_card_inter (D.part (e k)) C.carrier
  rw [C.part_difference_card D hi,C.size,ep] at left
  rw [D.part_difference_card C hj,D.size,← card] at right
  omega

end OrientedBlowup.WeightedCopy

#print axioms OrientedBlowup.WeightedCopy.overlap_equiv_weight_balance

-- Replay after LiteralLower.
namespace OrientedBlowup

theorem isPrime_iff_finset_modules {I : Type*} [Fintype I] [DecidableEq I] {Q : I → I → Prop} :
    IsPrime Q ↔ ∀ M : Finset I,
      (∀ k ∉ M, ∀ a ∈ M, ∀ b ∈ M, Q k a ↔ Q k b) →
      M.card ≤ 1 ∨ M = Finset.univ := by
  classical
  constructor
  · intro hp M hm
    rcases hp (M : Set I) (by exact hm) with hs | he
    · exact Or.inl (Finset.card_le_one.mpr (fun x hx y hy => hs hx hy))
    · right
      ext k
      simp only [Finset.mem_univ,iff_true]
      change k ∈ (M : Set I)
      exact he.symm ▸ Set.mem_univ k
  · intro hf M hm
    let L := M.toFinset
    have prop : ∀ k ∉ L, ∀ a ∈ L, ∀ b ∈ L, Q k a ↔ Q k b :=
      fun k hk a ha b hb => hm k (by simpa [L] using hk) a (by simpa [L] using ha)
        b (by simpa [L] using hb)
    rcases hf L prop with h | h
    · left
      intro a ha b hb
      exact Finset.card_le_one.mp h a (by simpa [L] using ha) b (by simpa [L] using hb)
    · right
      apply Set.eq_univ_of_forall
      intro k
      have hk : k ∈ L := by rw [h]; exact Finset.mem_univ _
      simpa [L] using hk

def twoGoodSixArc (i j : Fin 6) : Prop :=
  (i,j) ∈ ({(0,1),(2,0),(3,0),(4,0),(0,5),(2,1),(1,3),(4,1),(5,1),(3,2),
    (4,2),(5,2),(4,3),(5,3),(5,4)} : Finset (Fin 6 × Fin 6))

instance twoGoodSixArc_decidable : DecidableRel twoGoodSixArc := by
  intro i j
  unfold twoGoodSixArc
  infer_instance

theorem twoGoodSixArc_tournament : Tournament twoGoodSixArc := by
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, by
    exact (by decide +kernel : ∀ i j, i ≠ j → twoGoodSixArc i j ∨ twoGoodSixArc j i)⟩

theorem twoGoodSixArc_prime : IsPrime twoGoodSixArc :=
  isPrime_iff_finset_modules.mpr (by decide +kernel)

private theorem twoGoodSixArc_deleted_two : PrimeDeletedCard twoGoodSixArc 2 :=
  isPrime_iff_finset_modules.mpr (by decide +kernel)

private theorem twoGoodSixArc_deleted_four : PrimeDeletedCard twoGoodSixArc 4 :=
  isPrime_iff_finset_modules.mpr (by decide +kernel)

private theorem twoGoodSixArc_deleted_zero_not_prime : ¬ PrimeDeletedCard twoGoodSixArc 0 := by
  intro h
  let i : {k : Fin 6 // k ≠ 0} := ⟨4,by decide +kernel⟩
  let j : {k : Fin 6 // k ≠ 0} := ⟨5,by decide +kernel⟩
  let M : Finset {k : Fin 6 // k ≠ 0} := {i,j}
  have hm : ∀ k ∉ M, ∀ a ∈ M, ∀ b ∈ M, twoGoodSixArc k.1 a.1 ↔ twoGoodSixArc k.1 b.1 := by
    decide +kernel
  rcases isPrime_iff_finset_modules.mp h M hm with h | h
  · exact (by decide +kernel : ¬ M.card ≤ 1) h
  · exact (by decide +kernel : M ≠ Finset.univ) h

/-- The extension from all good deletions to two good deletions is strict. -/
theorem two_good_not_all_good : ∃ Q : Fin 6 → Fin 6 → Prop, Tournament Q ∧ IsPrime Q ∧
    (∃ i j, i ≠ j ∧ PrimeDeletedCard Q i ∧ PrimeDeletedCard Q j) ∧
    ∃ k, ¬ PrimeDeletedCard Q k :=
  ⟨twoGoodSixArc,twoGoodSixArc_tournament,twoGoodSixArc_prime,
    ⟨2,4,by decide +kernel,twoGoodSixArc_deleted_two,twoGoodSixArc_deleted_four⟩,
    0,twoGoodSixArc_deleted_zero_not_prime⟩

end OrientedBlowup

#print axioms OrientedBlowup.two_good_not_all_good

-- Replay after LiteralLower.
namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I] {A B : V → V → Prop}
variable {Q : I → I → Prop} {w : I → ℕ}

omit [DecidableEq V] [Fintype I] in
def WeightedCopy.enlarge_weighted_base (C : WeightedCopy A Q w)
    (hsub : ∀ x y, A x y → B x y) (hB : Oriented B) (hQ : Complete Q) : WeightedCopy B Q w where
  part := C.part
  size := C.size
  disjoint := C.disjoint
  cross i j hn a ha b hb := by
    constructor
    · intro hab
      rcases hQ i j hn with he | he
      · exact he
      · exact (hB.2 a b hab (hsub b a ((C.cross _ _ hn.symm b hb a ha).mpr he))).elim
    · intro he
      exact hsub a b ((C.cross _ _ hn a ha b hb).mpr he)

variable [Fintype V]

theorem weighted_base_greedy_max_extension (C : WeightedCopy A Q w)
    (hA : Oriented A) (hQ : Complete Q) (hf : ¬ WeightedBasePlusCopy A Q w)
    (touchA : ∀ x y, A x y → x ∈ C.carrier ∨ y ∈ C.carrier) :
    ∃ B : V → V → Prop, Oriented B ∧ WeightedBaseLiteralSat B Q w ∧
      (arcs B).card ≤ (∑ i, w i)*Fintype.card V := by
  classical
  let touch (a b : V) := a ∈ C.carrier ∨ b ∈ C.carrier
  let candidates : Set (V → V → Prop) :=
    {B | Oriented B ∧ ¬ WeightedBasePlusCopy B Q w ∧
         (∀ a b, A a b → B a b) ∧ (∀ a b, B a b → touch a b)}
  have init : A ∈ candidates := ⟨hA,hf,fun _ _ h => h,touchA⟩
  obtain ⟨B,hBmax⟩ := (Set.toFinite candidates).exists_maximalFor
    (fun B => (arcs B).card) candidates ⟨A,init⟩
  obtain ⟨hB,hfree,hbase,htouch⟩ := hBmax.1
  refine ⟨B,hB,⟨hfree,?_⟩,?_⟩
  · intro x y he hn
    by_cases hxy : touch x y
    · by_contra hp
      let D := Insert B x y
      have hm : D ∈ candidates := by
        refine ⟨insert_oriented hB he hn,hp,fun a b ha => Or.inl (hbase a b ha),?_⟩
        intro a b hb
        rcases hb with hb | ⟨rfl,rfl⟩
        · exact htouch a b hb
        · exact hxy
      have le : arcs B ⊆ arcs D := fun p hp => mem_arcs.mpr (Or.inl (mem_arcs.mp hp))
      have strict : arcs B ⊂ arcs D := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨le,fun e => hn (Or.inl (mem_arcs.mp (e.symm ▸
          (mem_arcs.mpr (Or.inr ⟨rfl,rfl⟩) : (x,y) ∈ arcs D))))⟩
      exact (not_le_of_gt (Finset.card_lt_card strict)) (hBmax.2 hm (Finset.card_le_card le))
    · let D := Insert B x y
      let E := C.enlarge_weighted_base (B := D) (fun a b h' => Or.inl (hbase a b h'))
        (insert_oriented hB he hn) hQ
      exact ⟨E,x,y,Or.inr ⟨rfl,rfl⟩, (fun h => hxy (Or.inl h)), (fun h => hxy (Or.inr h))⟩
  · let T := C.carrier.product (Finset.univ : Finset V)
    let f (p : V×V) := if p.1 ∈ C.carrier then p else (p.2,p.1)
    have maps : Set.MapsTo f (arcs B : Set (V×V)) T := by
      rintro ⟨x,y⟩ hx
      have hh := htouch x y (mem_arcs.mp hx)
      by_cases this : x ∈ C.carrier
      · simp [f,T,this]
      · have hy := hh.resolve_left this
        simp [f,T,this,hy]
    have inj : (arcs B : Set (V×V)).InjOn f := by
      rintro ⟨x,y⟩ hx ⟨a,b⟩ ha e
      by_cases xx : x ∈ C.carrier <;> by_cases aa : a ∈ C.carrier
      · simpa [f,xx,aa] using e
      · have ep : x=b ∧ y=a := by simpa [f,xx,aa] using e
        have rev : B y x := by rw [ep.2,ep.1]; exact mem_arcs.mp ha
        exact (hB.2 x y (mem_arcs.mp hx) rev).elim
      · have ep : y=a ∧ x=b := by simpa [f,xx,aa] using e
        obtain ⟨rfl,rfl⟩ := ep
        exact (hB.2 x y (mem_arcs.mp hx) (mem_arcs.mp ha)).elim
      · have ep : y=b ∧ x=a := by simpa [f,xx,aa] using e
        exact Prod.ext ep.2 ep.1
    have hh := Finset.card_le_card_of_injOn f maps inj
    simpa [T,C.carrier_size] using hh

abbrev BaseWeightedPoints (w : I → ℕ) := Σ i : I, Fin (w i)

def weightedTube (Q : I → I → Prop) (e : BaseWeightedPoints w ↪ V)
    (x y : V) : Prop :=
  ∃ a b, e a = x ∧ e b = y ∧ Q a.1 b.1

omit [DecidableEq V] [Fintype I] [Fintype V] in
theorem weightedTube_arc (e : BaseWeightedPoints w ↪ V) (a b : BaseWeightedPoints w) :
    weightedTube Q e (e a) (e b) ↔ Q a.1 b.1 := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rwa [e.injective hx,e.injective hy] at h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

omit [DecidableEq V] [Fintype I] [Fintype V] in
theorem weightedTube_oriented (hQ : Oriented Q) (e : BaseWeightedPoints w ↪ V) :
    Oriented (weightedTube Q e) := by
  constructor
  · rintro _ ⟨a,b,ha,hb,h⟩
    have e' := e.injective (ha.trans hb.symm)
    exact hQ.1 _ (e' ▸ h)
  · rintro _ _ ⟨a,b,ha,hb,h⟩ ⟨c,d,hc,hd,h'⟩
    have eb := e.injective (hc.trans hb.symm)
    have ea := e.injective (hd.trans ha.symm)
    rw [eb,ea] at h'
    exact hQ.2 _ _ h h'

omit [DecidableEq V] [Fintype I] [Fintype V] in
def weightedPointPlace (e : BaseWeightedPoints w ↪ V) (i : I) : Fin (w i) ↪ V :=
  ⟨fun p => e ⟨i,p⟩,fun _ _ h => (Sigma.mk.inj_iff.mp (e.injective h)).2.eq⟩

omit [DecidableEq V] [Fintype I] [Fintype V] in
def weightedTube_copy (e : BaseWeightedPoints w ↪ V) :
    WeightedCopy (weightedTube Q e) Q w where
  part i := Finset.univ.map (weightedPointPlace e i)
  size i := by simp
  disjoint i j hn := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_map.mp hy
    exact hn (congrArg Sigma.fst (e.injective h.symm))
  cross i j ne x hx y hy := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact weightedTube_arc e ⟨i,a⟩ ⟨j,b⟩

variable [DecidableEq I]

omit [DecidableEq I] [Fintype V] in
theorem weightedTube_carrier (e : BaseWeightedPoints w ↪ V) :
    (weightedTube_copy (Q := Q) e).carrier =
      (Finset.univ : Finset (BaseWeightedPoints w)).map e := by
  ext x
  rw [WeightedCopy.mem_carrier,Finset.mem_map]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hi
    exact ⟨⟨i,p⟩,Finset.mem_univ _,rfl⟩
  · rintro ⟨⟨i,p⟩,_,rfl⟩
    exact ⟨i,Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩

omit [Fintype V] [DecidableEq I] in
theorem weightedTube_no_plus (hQ : Complete Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (e : BaseWeightedPoints w ↪ V) :
    ¬ WeightedBasePlusCopy (weightedTube Q e) Q w := by
  classical
  rintro ⟨C,x,y,arc,hx,_⟩
  let core := (Finset.univ : Finset (BaseWeightedPoints w)).map e
  have inc : C.carrier ⊆ core := by
    intro v hv
    obtain ⟨a,b,_,ha,_⟩ := C.two_neighbors_weighted_base hQ hq hw hv
    rcases ha with ⟨i,j,hi,hj,_⟩ | ⟨i,j,hi,hj,_⟩
    · exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩
    · exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩
  have eq : C.carrier = core := Finset.eq_of_subset_of_card_le inc
    (by simp [core, BaseWeightedPoints, Fintype.card_sigma, C.carrier_size])
  obtain ⟨a,b,ha,hb,_⟩ := arc
  exact hx (eq.symm ▸ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩ : x ∈ core))

omit [DecidableEq I] in
theorem weighted_base_linear_upper_at_order (hQ : Tournament Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (hn : (∑ i, w i) ≤ Fintype.card V) :
    ∃ B : V → V → Prop, Oriented B ∧ WeightedBaseLiteralSat B Q w ∧
      (arcs B).card ≤ (∑ i, w i)*Fintype.card V := by
  have nn : Fintype.card (BaseWeightedPoints w) ≤ Fintype.card V := by
    simpa [BaseWeightedPoints,Fintype.card_sigma] using hn
  let e : BaseWeightedPoints w ↪ V := (Fintype.equivFin _).toEmbedding.trans
    ((Fin.castLEEmb nn).trans (Fintype.equivFin V).symm.toEmbedding)
  apply weighted_base_greedy_max_extension (weightedTube_copy (Q := Q) e)
    (weightedTube_oriented hQ.1 e) hQ.2 (weightedTube_no_plus hQ.2 hq hw e)
  intro x y h
  obtain ⟨a,b,ha,hb,_⟩ := h
  left
  rw [weightedTube_carrier]
  exact Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩

theorem weighted_distinct_two_good_linear (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 4 ≤ Fintype.card I) (hw : ∀ i, 0 < w i) (distinct : Function.Injective w)
    {i j : I} (ij : i ≠ j) (goodi : PrimeDeletedCard Q i) (goodj : PrimeDeletedCard Q j)
    (hn : (∑ i, w i) ≤ Fintype.card V) :
    (∃ B : V → V → Prop, Oriented B ∧ WeightedBaseLiteralSat B Q w ∧
      (arcs B).card ≤ (∑ i, w i)*Fintype.card V) ∧
    ∀ B : V → V → Prop, WeightedBaseLiteralSat B Q w → Fintype.card V ≤ 2*(arcs B).card+1 :=
  ⟨weighted_base_linear_upper_at_order hQ (by omega) hw hn,
    fun _ sat => weighted_distinct_two_good_linear_lower hQ hp hq hw distinct ij goodi goodj sat⟩

end OrientedBlowup

#print axioms OrientedBlowup.weighted_distinct_two_good_linear
