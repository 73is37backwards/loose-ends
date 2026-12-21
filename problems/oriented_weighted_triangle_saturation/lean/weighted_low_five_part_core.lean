module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_ratio
public import problems.oriented_weighted_triangle_saturation.lean.weighted_low_witness

@[expose] public section

namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}
variable {u : ℕ} {hi : Fin 3}

structure FixedLowCut (C E : WeightedCopy A triangleArc w) (hi k : Fin 3) where
  entry : Fin 3
  rest : Fin 3
  entry_ne_hi : entry ≠ hi
  rest_ne_hi : rest ≠ hi
  rest_ne_entry : rest ≠ entry
  entries : E.part entry = E.carrier \ C.carrier
  remainder : E.part rest = C.part hi \ E.part hi
  high_eq : E.part hi = (C.part hi ∩ E.part hi) ∪ C.part k
  direction : triangleArc hi entry ↔ triangleArc hi k

theorem two_low_fixed_cut
    (C D E : WeightedCopy A triangleArc w) (rules : WeightedTriangleCoreRules A w)
    (hpos : ∀ k, 0 < w k) (hu : 0 < u) (hw : ∀ k, w k = if k = hi then 2*u else u)
    {d k j : Fin 3} (khi : k ≠ hi) (jhi : j ≠ hi) (jk : j ≠ k)
    (kr : triangleRotate d k = hi)
    (ht : (C.carrier \ D.carrier).card = 2*u-u)
    (lost : C.carrier \ D.carrier ⊆ C.part hi)
    (gained : D.carrier \ C.carrier ⊆ D.part hi)
    (align : ∀ m, C.part m ∩ D.carrier = D.part (triangleRotate d m) ∩ C.carrier)
    (Efull : C.carrier \ E.carrier = C.part j) :
    (C.carrier \ D.carrier = C.part hi \ E.part hi) ∧
      (D.carrier \ C.carrier = E.carrier \ C.carrier) ∧ Nonempty (FixedLowCut C E hi k) := by
  classical
  have hh : u < 2*u := by omega
  obtain ⟨inc,cardT,highsub⟩ := C.two_low_high_card_meets_low_card D E rules hpos hh hw
    khi jhi jk kr ht lost gained align Efull
  let T := C.part hi ∩ D.carrier
  have dis : Disjoint T (C.part k) := Finset.disjoint_left.mpr
    (fun x hx hk => khi (C.unique_part hk (Finset.mem_inter.mp hx).1))
  have eq_high : T ∪ C.part k = E.part hi := Finset.eq_of_subset_of_card_le highsub (by
    rw [Finset.card_union_of_disjoint dis,cardT,C.size,E.size,
      two_low_weight_low hw khi,two_low_weight_high hw]; omega)
  have heqC : C.part hi ∩ E.part hi = T := by
    ext x
    rw [← eq_high]
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨hx,h⟩ => h.resolve_right (fun hk => khi (C.unique_part hk hx)),
      fun h => ⟨(Finset.mem_inter.mp h).1,Or.inl h⟩⟩
  have eq_lost : C.carrier \ D.carrier = C.part hi \ E.part hi := by
    ext x
    rw [Finset.mem_sdiff,Finset.mem_sdiff]
    constructor
    · rintro ⟨hxC,hxD⟩
      have hh' := lost (Finset.mem_sdiff.mpr ⟨hxC,hxD⟩)
      exact ⟨hh',fun hxE => hxD (Finset.mem_inter.mp (heqC ▸ Finset.mem_inter.mpr ⟨hh',hxE⟩)).2⟩
    · rintro ⟨hx,hn⟩
      exact ⟨C.part_subset hi hx,fun hd => hn (highsub (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hd⟩)))⟩
  have eq_entries : D.carrier \ C.carrier = E.carrier \ C.carrier :=
    Finset.eq_of_subset_of_card_le inc (by
      rw [← C.difference_card_eq E, ← C.difference_card_eq D, Efull, ht, C.size,
        two_low_weight_low hw jhi]; omega)
  have missing : ¬ C.Survives (C.carrier ∩ E.carrier) j := by
    rintro ⟨x,hx,h⟩
    exact (Finset.mem_sdiff.mp (Efull.symm ▸ h)).2 (Finset.mem_inter.mp hx).2
  obtain ⟨c,_,_,entries,ew⟩ := C.whole_loss_both E (rules.outside C) (rules.outside E) hpos missing
  have cne : c ≠ hi := by
    intro e
    rw [e,two_low_weight_high hw,two_low_weight_low hw jhi] at ew
    omega
  obtain ⟨p,ph,pc⟩ := triangleArc_third_index hi c cne.symm
  have cover (m : Fin 3) (mc : m ≠ c) (mh : m ≠ hi) : m = p := by
    have test : ∀ m p hi c : Fin 3, p ≠ hi → p ≠ c → hi ≠ c → m ≠ c → m ≠ hi → m = p := by decide +kernel
    exact test m p hi c ph pc cne.symm mc mh
  have Ckeep (m : Fin 3) (hm : m ≠ j) (x : V) (hx : x ∈ C.part m) : x ∈ E.carrier := by
    by_contra hn
    exact hm (C.unique_part hx (Efull ▸ Finset.mem_sdiff.mpr ⟨C.part_subset m hx,hn⟩))
  have rem : E.part p = C.part hi \ E.part hi := by
    ext x
    rw [Finset.mem_sdiff]
    constructor
    · intro hx
      have xc : x ∈ C.carrier := by
        by_contra hn
        exact pc (E.unique_part hx (entries ▸ Finset.mem_sdiff.mpr ⟨E.part_subset p hx,hn⟩))
      obtain ⟨m,hm⟩ := C.mem_carrier.mp xc
      have mhi : m = hi := by
        by_contra nothi
        have mj : m ≠ j := fun e => (Finset.mem_sdiff.mp (Efull.symm ▸ (e ▸ hm))).2
          (E.part_subset p hx)
        have test : ∀ m k hi j : Fin 3, k ≠ hi → k ≠ j → hi ≠ j → m ≠ j → m ≠ hi → m = k := by decide +kernel
        have eq : m=k := test m k hi j khi jk.symm jhi.symm mj nothi
        exact ph (E.unique_part hx (highsub (Finset.mem_union_right T (eq ▸ hm))))
      exact ⟨mhi ▸ hm, fun hn => ph (E.unique_part hx hn)⟩
    · rintro ⟨hx,hn⟩
      obtain ⟨m,hm⟩ := E.mem_carrier.mp (Ckeep hi jhi.symm x hx)
      have mc : m ≠ c := fun e => (Finset.mem_sdiff.mp (entries.symm ▸ (e ▸ hm))).2
        (C.part_subset hi hx)
      exact (cover m mc (fun e => hn (e ▸ hm))) ▸ hm
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [cardT]; exact hu)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [← C.difference_card_eq D,ht]; omega)
  have xE : x ∈ E.part hi := highsub (Finset.mem_union_left _ hx)
  have vE : v ∈ E.part c := entries ▸ (eq_entries ▸ hv)
  have xD := (Finset.mem_inter.mp (align hi ▸ (show x ∈ C.part hi ∩ D.carrier from hx))).1
  have dn : triangleRotate d hi ≠ hi := fun e => khi (triangleRotate_injective d (kr.trans e.symm))
  have ed : A x v ↔ triangleArc hi k :=
    (D.cross _ _ dn x xD v (gained hv)).trans (kr ▸ triangleRotate_preserves d hi k)
  have dir := (E.cross hi c cne.symm x xE v vE).symm.trans ed
  exact ⟨eq_lost,eq_entries,⟨⟨c,p,cne,ph,pc,entries.symm,rem,by rw [heqC,eq_high],dir⟩⟩⟩

end OrientedBlowup.WeightedCopy



namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ} {u : ℕ}

structure PairedLowCuts (C EA EB : WeightedCopy A triangleArc w) where
  cutA : FixedLowCut C EA 0 2
  cutB : FixedLowCut C EB 0 1
  loseX : ∃ D : WeightedCopy A triangleArc w, C.carrier \ D.carrier = C.part 0 \ EB.part 0
  loseY : ∃ D : WeightedCopy A triangleArc w, C.carrier \ D.carrier = C.part 0 \ EA.part 0
  highCards : ∀ D : WeightedCopy A triangleArc w, ∀ b ∈ C.part 0, b ∉ D.carrier →
    ((C.carrier \ D.carrier = C.part 0 \ EB.part 0) ∧
        (D.carrier \ C.carrier = EB.carrier \ C.carrier)) ∨
    ((C.carrier \ D.carrier = C.part 0 \ EA.part 0) ∧
        (D.carrier \ C.carrier = EA.carrier \ C.carrier))
  cardX : (C.part 0 \ EB.part 0).card = u
  cardY : (C.part 0 \ EA.part 0).card = u

theorem two_low_paired_cuts (C EA EB : WeightedCopy A triangleArc w) (hA : Oriented A)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i) (hu : 0 < u)
    (hw : ∀ k, w k = if k = 0 then 2*u else u)
    (fullA : C.carrier \ EA.carrier = C.part 1) (fullB : C.carrier \ EB.carrier = C.part 2) :
    Nonempty (PairedLowCuts (u := u) C EA EB) := by
  classical
  have hh : u < 2*u := by omega
  have classify (D : WeightedCopy A triangleArc w) (b : V) (hb : b ∈ C.part 0) (hn : b ∉ D.carrier) :
      (C.carrier \ D.carrier = C.part 0 \ EB.part 0 ∧
        D.carrier \ C.carrier = EB.carrier \ C.carrier ∧
        Nonempty (FixedLowCut C EB 0 1)) ∨
      (C.carrier \ D.carrier = C.part 0 \ EA.part 0 ∧
        D.carrier \ C.carrier = EA.carrier \ C.carrier ∧
        Nonempty (FixedLowCut C EA 0 2)) := by
    obtain ⟨ht,d,hd,hl,hg,align⟩ := C.two_low_high_card D hA rules hpos hh hw hb hn
    obtain ⟨k,kr⟩ := triangleRotate_surjective d 0
    have kn : k ≠ 0 := fun e => triangleRotate_nonzero_ne_self d 0 hd (e ▸ kr)
    have er : k = 1 ∨ k = 2 := (by decide +kernel : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) k kn
    rcases er with rfl | rfl
    · exact Or.inl (C.two_low_fixed_cut D EB rules hpos hu hw kn (by decide +kernel) (by decide +kernel)
        kr ht hl hg align fullB)
    · exact Or.inr (C.two_low_fixed_cut D EA rules hpos hu hw kn (by decide +kernel) (by decide +kernel)
        kr ht hl hg align fullA)
  have sizeLoss (D : WeightedCopy A triangleArc w) {b : V}
      (hb : b ∈ C.part 0) (hn : b ∉ D.carrier) : (C.carrier \ D.carrier).card = u := by
    have ht := (C.two_low_high_card D hA rules hpos hh hw hb hn).1
    omega
  have findOther {S : Finset V} (hs : S.card = u) : ∃ x ∈ C.part 0, x ∉ S := by
    by_contra hn
    push Not at hn
    have h := Finset.card_le_card hn
    rw [C.size,two_low_weight_high hw,hs] at h
    omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos 0 : 0 < (C.part 0).card)
  obtain ⟨D,hD⟩ := rules.avoid b
  have hc := sizeLoss D hb hD
  have allCards (D : WeightedCopy A triangleArc w) (b : V) (hb : b ∈ C.part 0)
      (hn : b ∉ D.carrier) :
      ((C.carrier \ D.carrier = C.part 0 \ EB.part 0) ∧
          (D.carrier \ C.carrier = EB.carrier \ C.carrier)) ∨
      ((C.carrier \ D.carrier = C.part 0 \ EA.part 0) ∧
          (D.carrier \ C.carrier = EA.carrier \ C.carrier)) := by
    rcases classify D b hb hn with h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩
  rcases classify D b hb hD with ⟨hX,_,⟨cutB⟩⟩ | ⟨hY,_,⟨cutA⟩⟩
  · have cardX := hX ▸ hc
    obtain ⟨b',hb',nb'⟩ := findOther cardX
    obtain ⟨E,hE⟩ := rules.avoid b'
    rcases classify E b' hb' hE with ⟨hX',_,_⟩ | ⟨hY',_,⟨cutA⟩⟩
    · exact (nb' (hX' ▸ Finset.mem_sdiff.mpr ⟨C.part_subset _ hb',hE⟩)).elim
    · exact ⟨⟨cutA,cutB,⟨D,hX⟩,⟨E,hY'⟩,allCards,cardX,hY' ▸ sizeLoss E hb' hE⟩⟩
  · have cardY := hY ▸ hc
    obtain ⟨b',hb',nb'⟩ := findOther cardY
    obtain ⟨E,hE⟩ := rules.avoid b'
    rcases classify E b' hb' hE with ⟨hX',_,⟨cutB⟩⟩ | ⟨hY',_,_⟩
    · exact ⟨⟨cutA,cutB,⟨E,hX'⟩,⟨D,hY⟩,allCards,hX' ▸ sizeLoss E hb' hE,cardY⟩⟩
    · exact (nb' (hY' ▸ Finset.mem_sdiff.mpr ⟨C.part_subset _ hb',hE⟩)).elim

end OrientedBlowup.WeightedCopy



namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] [Fintype V] {A : V → V → Prop} {w : Fin 3 → ℕ} {u : ℕ}

theorem two_low_outside_common (C EA EB : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i) (hu : 0 < u)
    (hw : ∀ k, w k = if k = 0 then 2*u else u)
    (fullA : C.carrier \ EA.carrier = C.part 1) (fullB : C.carrier \ EB.carrier = C.part 2)
    (P : PairedLowCuts (u := u) C EA EB) :
    EA.carrier \ C.carrier = C.carrierᶜ ∧ EB.carrier \ C.carrier = C.carrierᶜ ∧ C.carrierᶜ.card = u := by
  classical
  have hh : u < 2*u := by omega
  let U := EA.carrier \ C.carrier
  let U' := EB.carrier \ C.carrier
  have sz (D : WeightedCopy A triangleArc w) (j : Fin 3) (hj : j ≠ 0)
      (e : C.carrier \ D.carrier = C.part j) : (D.carrier \ C.carrier).card = u := by
    rw [← C.difference_card_eq D,e,C.size,two_low_weight_low hw hj]
  have bu (v : V) (hv : v ∈ U') (x : V) (hx : x ∈ C.part 1) : A x v := by
    have vx : x ∈ EB.part 0 := P.cutB.high_eq.symm ▸ Finset.mem_union_right _ hx
    have ve : v ∈ EB.part P.cutB.entry := P.cutB.entries.symm ▸ hv
    exact EB.arc_of_triangle_parts vx ve (P.cutB.direction.mpr (by decide +kernel))
  have au (v : V) (hv : v ∈ U) (x : V) (hx : x ∈ C.part 2) : A v x := by
    have vx : x ∈ EA.part 0 := P.cutA.high_eq.symm ▸ Finset.mem_union_right _ hx
    have ve : v ∈ EA.part P.cutA.entry := P.cutA.entries.symm ▸ hv
    apply EA.arc_of_triangle_parts ve vx
    apply (triangleArc_complete 0 P.cutA.entry P.cutA.entry_ne_hi.symm).resolve_left
    exact fun h => (by decide +kernel : ¬ triangleArc 0 2) (P.cutA.direction.mp h)
  have incl : U' ⊆ U := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨?_,(Finset.mem_sdiff.mp hv).2⟩
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos 1 : 0 < (C.part 1).card)
    have na := (Finset.mem_sdiff.mp (fullA.symm ▸ ha)).2
    by_contra nv
    exact rules.outside EA a na v nv (Or.inl (bu v hv a ha))
  have ee : U' = U := Finset.eq_of_subset_of_card_le incl
    (by change (EA.carrier \ C.carrier).card ≤ (EB.carrier \ C.carrier).card
        rw [sz EA 1 (by decide +kernel) fullA,sz EB 2 (by decide +kernel) fullB])
  have in_low_card (D : WeightedCopy A triangleArc w) (j : Fin 3) (jn : j ≠ 0)
      {b : V} (hb : b ∈ C.part j) (hn : b ∉ D.carrier) : D.carrier \ C.carrier = U := by
    have full := C.two_low_small_card_whole D rules hpos hh hw jn hb hn
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      refine Finset.mem_sdiff.mpr ⟨?_,(Finset.mem_sdiff.mp hv).2⟩
      by_contra nv
      have j12 := (by decide +kernel : ∀ j : Fin 3, j ≠ 0 → j=1 ∨ j=2) j jn
      have adj : Adj A v b := by
        rcases j12 with rfl | rfl
        · exact Or.inr (bu v (ee.symm ▸ hv) b hb)
        · exact Or.inl (au v hv b hb)
      exact rules.outside D v nv b hn adj
    · change (D.carrier \ C.carrier).card ≤ (EA.carrier \ C.carrier).card
      rw [sz D j jn full,sz EA 1 (by decide +kernel) fullA]
  have Ucover : U = C.carrierᶜ := by
    ext v
    rw [Finset.mem_compl]
    refine ⟨fun h => (Finset.mem_sdiff.mp h).2, ?_⟩
    intro nv
    obtain ⟨b,adj⟩ := rules.active v
    have bc : b ∈ C.carrier := by
      by_contra hn
      exact rules.outside C v nv b hn adj
    obtain ⟨j,hb⟩ := C.mem_carrier.mp bc
    obtain ⟨D,hn⟩ := rules.avoid b
    have vd : v ∈ D.carrier := by
      by_contra h
      exact rules.outside D v h b hn adj
    have el : D.carrier \ C.carrier = U := by
      by_cases j0 : j = 0
      · subst j
        rcases P.highCards D b hb hn with h | h
        · exact h.2.trans ee
        · exact h.2
      · exact in_low_card D j j0 hb hn
    exact el ▸ Finset.mem_sdiff.mpr ⟨vd,nv⟩
  exact ⟨Ucover,ee.trans Ucover, Ucover ▸ sz EA 1 (by decide +kernel) fullA⟩

omit [Fintype V] in
theorem two_low_high_partition (C EA EB : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hw : ∀ k, w k = if k = 0 then 2*u else u)
    (P : PairedLowCuts (u := u) C EA EB) :
    (C.part 0 \ EB.part 0) ∪ (C.part 0 \ EA.part 0) = C.part 0 ∧
    Disjoint (C.part 0 \ EB.part 0) (C.part 0 \ EA.part 0) := by
  classical
  let X := C.part 0 \ EB.part 0
  let Y := C.part 0 \ EA.part 0
  have all : X ∪ Y = C.part 0 := by
    ext x
    rw [Finset.mem_union]
    refine ⟨fun h => h.elim (fun h => (Finset.mem_sdiff.mp h).1) (fun h => (Finset.mem_sdiff.mp h).1),
      fun hx => ?_⟩
    obtain ⟨D, hd⟩ := rules.avoid x
    have he : x ∈ C.carrier \ D.carrier := Finset.mem_sdiff.mpr ⟨C.part_subset 0 hx,hd⟩
    rcases P.highCards D x hx hd with h | h
    · exact Or.inl (show x ∈ C.part 0 \ EB.part 0 from h.1 ▸ he)
    · exact Or.inr (show x ∈ C.part 0 \ EA.part 0 from h.1 ▸ he)
  have count := Finset.card_union_add_card_inter X Y
  rw [all,C.size,two_low_weight_high hw,P.cardX,P.cardY] at count
  have empty : (X ∩ Y).card = 0 := by omega
  exact ⟨all, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp empty)⟩

end OrientedBlowup.WeightedCopy



namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] [Fintype V] {A : V → V → Prop} {w : Fin 3 → ℕ} {u : ℕ}

theorem two_low_five_part_core_of_paired (C EA EB : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w)
    (hpos : ∀ i, 0 < w i) (hu : 0 < u) (hw : ∀ k, w k = if k = 0 then 2*u else u)
    (fullA : C.carrier \ EA.carrier = C.part 1) (fullB : C.carrier \ EB.carrier = C.part 2)
    (P : PairedLowCuts (u := u) C EA EB) :
    ∃ B : WeightedCopy A cyclicFiveArc (fun _ => u), B.carrier = Finset.univ ∧
      ∀ i x y, x ∈ B.part i → y ∈ B.part i → ¬ A x y := by
  classical
  let X := C.part 0 \ EB.part 0
  let Y := C.part 0 \ EA.part 0
  let L := C.part 1
  let R := C.part 2
  let U := C.carrierᶜ
  obtain ⟨eqX,dis⟩ := C.two_low_high_partition EA EB rules hw P
  obtain ⟨eUA,eUB,cardU⟩ := C.two_low_outside_common EA EB rules hpos hu hw fullA fullB P
  have xM : X ⊆ C.part 0 := Finset.sdiff_subset
  have yM : Y ⊆ C.part 0 := Finset.sdiff_subset
  have xE : X = C.part 0 ∩ EA.part 0 := by
    ext x
    rw [Finset.mem_inter]
    refine ⟨fun h => ⟨xM h, ?_⟩, fun h => ?_⟩
    · by_contra hn
      exact Finset.disjoint_left.mp dis h (show x ∈ C.part 0 \ EA.part 0 from Finset.mem_sdiff.mpr ⟨xM h,hn⟩)
    · apply (Finset.mem_union.mp (eqX.symm ▸ h.1)).resolve_right
      exact fun hn => (Finset.mem_sdiff.mp (show x ∈ C.part 0 \ EA.part 0 from hn)).2 h.2
  have yE : Y = C.part 0 ∩ EB.part 0 := by
    ext x
    rw [Finset.mem_inter]
    refine ⟨fun h => ⟨yM h, ?_⟩, fun h => ?_⟩
    · by_contra hn
      exact Finset.disjoint_left.mp dis
        (show x ∈ C.part 0 \ EB.part 0 from Finset.mem_sdiff.mpr ⟨yM h,hn⟩) h
    · apply (Finset.mem_union.mp (eqX.symm ▸ h.1)).resolve_left
      exact fun hn => (Finset.mem_sdiff.mp (show x ∈ C.part 0 \ EB.part 0 from hn)).2 h.2
  have highA : EA.part 0 = X ∪ R := by rw [xE]; exact P.cutA.high_eq
  have highB : EB.part 0 = Y ∪ L := by rw [yE]; exact P.cutB.high_eq
  have XB : EB.part P.cutB.rest = X := P.cutB.remainder
  have WA : EA.part P.cutA.entry = U := P.cutA.entries.trans eUA
  have WB : EB.part P.cutB.entry = U := P.cutB.entries.trans eUB
  have duA : triangleArc P.cutA.entry 0 := by
    apply (triangleArc_complete 0 P.cutA.entry P.cutA.entry_ne_hi.symm).resolve_left
    exact fun h => (by decide +kernel : ¬ triangleArc 0 2) (P.cutA.direction.mp h)
  have duB : triangleArc 0 P.cutB.entry := P.cutB.direction.mpr (by decide +kernel)
  have dxB : triangleArc P.cutB.rest 0 := by
    have e : ∀ p q : Fin 3, p ≠ 0 → p ≠ q → triangleArc 0 q → triangleArc p 0 := by decide +kernel
    exact e _ _ P.cutB.rest_ne_hi P.cutB.rest_ne_entry duB
  let p : Fin 5 → Finset V := ![X,Y,L,U,R]
  have positive : ∀ i j, cyclicFiveArc i j → ∀ x ∈ p i, ∀ y ∈ p j, A x y := by
    have lookup : ∀ i j : Fin 5, cyclicFiveArc i j →
        (i=0 ∧ (j=1 ∨ j=2)) ∨ (i=1 ∧ (j=2 ∨ j=3)) ∨
        (i=2 ∧ (j=3 ∨ j=4)) ∨ (i=3 ∧ (j=4 ∨ j=0)) ∨
        (i=4 ∧ (j=0 ∨ j=1)) := by decide +kernel
    intro i j h x hx y hy
    rcases lookup i j h with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ |
      ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
    · exact EB.arc_of_triangle_parts (XB.symm ▸ (show x ∈ X from hx))
        (highB.symm ▸ Finset.mem_union_left L (show y ∈ Y from hy)) dxB
    · exact C.arc_of_triangle_parts (xM (show x ∈ X from hx)) (show y ∈ L from hy) (by decide +kernel)
    · exact C.arc_of_triangle_parts (yM (show x ∈ Y from hx)) (show y ∈ L from hy) (by decide +kernel)
    · exact EB.arc_of_triangle_parts (highB.symm ▸ Finset.mem_union_left L (show x ∈ Y from hx))
        (WB.symm ▸ (show y ∈ U from hy)) duB
    · exact EB.arc_of_triangle_parts (highB.symm ▸ Finset.mem_union_right Y (show x ∈ L from hx))
        (WB.symm ▸ (show y ∈ U from hy)) duB
    · exact C.arc_of_triangle_parts (show x ∈ L from hx) (show y ∈ R from hy) (by decide +kernel)
    · exact EA.arc_of_triangle_parts (WA.symm ▸ (show x ∈ U from hx))
        (highA.symm ▸ Finset.mem_union_right X (show y ∈ R from hy)) duA
    · exact EA.arc_of_triangle_parts (WA.symm ▸ (show x ∈ U from hx))
        (highA.symm ▸ Finset.mem_union_left R (show y ∈ X from hy)) duA
    · exact C.arc_of_triangle_parts (show x ∈ R from hx) (xM (show y ∈ X from hy)) (by decide +kernel)
    · exact C.arc_of_triangle_parts (show x ∈ R from hx) (yM (show y ∈ Y from hy)) (by decide +kernel)
  let B : WeightedCopy A cyclicFiveArc (fun _ => u) := by
    refine ⟨p,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact P.cardX
      · exact P.cardY
      · exact (C.size 1).trans (two_low_weight_low hw (by decide +kernel))
      · exact cardU
      · exact (C.size 2).trans (two_low_weight_low hw (by decide +kernel))
    · intro i j n
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases cyclicFiveArc_tournament.2 _ _ n with h | h
      · exact hA.1 x (positive i j h x hx x hy)
      · exact hA.1 x (positive j i h x hy x hx)
    · intro i j n x hx y hy
      refine ⟨?_,fun h => positive i j h x hx y hy⟩
      intro h
      exact (cyclicFiveArc_tournament.2 _ _ n).resolve_right
        (fun e => hA.2 x y h (positive j i e y hy x hx))
  refine ⟨B,?_,?_⟩
  · ext x
    simp only [Finset.mem_univ, iff_true]
    by_cases h : x ∈ C.carrier
    · obtain ⟨k,hk⟩ := C.mem_carrier.mp h
      fin_cases k
      · have he : x ∈ X ∪ Y := eqX.symm ▸ hk
        rcases Finset.mem_union.mp he with h | h
        · exact B.mem_carrier.mpr ⟨0,h⟩
        · exact B.mem_carrier.mpr ⟨1,h⟩
      · exact B.mem_carrier.mpr ⟨2,hk⟩
      · exact B.mem_carrier.mpr ⟨4,hk⟩
    · exact B.mem_carrier.mpr ⟨3,Finset.mem_compl.mpr h⟩
  · have no_inside (S : Finset V) (D : WeightedCopy A triangleArc w)
        (e : C.carrier \ D.carrier = S) :
        ∀ x y, x ∈ S → y ∈ S → ¬ A x y := by
      intro x y hx hy arc
      exact rules.outside D x (Finset.mem_sdiff.mp (e.symm ▸ hx)).2
        y (Finset.mem_sdiff.mp (e.symm ▸ hy)).2 (Or.inl arc)
    intro i x y hx hy
    fin_cases i
    · obtain ⟨D,e⟩ := P.loseX
      exact no_inside X D e x y hx hy
    · obtain ⟨D,e⟩ := P.loseY
      exact no_inside Y D e x y hx hy
    · exact no_inside L EA fullA x y hx hy
    · exact fun h => rules.outside C x (Finset.mem_compl.mp hx) y (Finset.mem_compl.mp hy) (Or.inl h)
    · exact no_inside R EB fullB x y hx hy

theorem two_low_five_part_core (C : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w)
    (hpos : ∀ i, 0 < w i) (hu : 0 < u) (hw : ∀ k, w k = if k = 0 then 2*u else u) :
    ∃ B : WeightedCopy A cyclicFiveArc (fun _ => u), B.carrier = Finset.univ ∧
      ∀ i x y, x ∈ B.part i → y ∈ B.part i → ¬ A x y := by
  have hh : u < 2*u := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos 1 : 0 < (C.part 1).card)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos 2 : 0 < (C.part 2).card)
  obtain ⟨EA,haE⟩ := rules.avoid a
  obtain ⟨EB,hbE⟩ := rules.avoid b
  have fullA := C.two_low_small_card_whole EA rules hpos hh hw (by decide +kernel) ha haE
  have fullB := C.two_low_small_card_whole EB rules hpos hh hw (by decide +kernel) hb hbE
  obtain ⟨P⟩ := C.two_low_paired_cuts EA EB hA rules hpos hu hw fullA fullB
  exact C.two_low_five_part_core_of_paired EA EB hA rules hpos hu hw fullA fullB P

end OrientedBlowup.WeightedCopy

