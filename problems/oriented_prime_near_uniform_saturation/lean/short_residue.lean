module

public import problems.oriented_double_weight_saturation.lean.core

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

namespace WeightedCopy

structure ShortAlignment (C D : WeightedCopy A Q w) (e : I ≃ I) (i j : I) : Prop where
  arc : ∀ a b, a ≠ b → (Q a b ↔ Q (e a) (e b))
  lose : C.carrier \ D.carrier ⊆ C.part i
  gain : D.carrier \ C.carrier ⊆ D.part j
  same : ∀ k, C.part k ∩ D.carrier = D.part (e k) ∩ C.carrier
  balance : ∀ k,
    w k + (if e k = j then (C.carrier \ D.carrier).card else 0) =
    w (e k) + (if k = i then (C.carrier \ D.carrier).card else 0)

theorem ShortAlignment.rev {C D : WeightedCopy A Q w} {e : I ≃ I} {i j : I}
    (h : ShortAlignment C D e i j) : ShortAlignment D C e.symm j i := by
  refine ⟨?_,h.gain,h.lose,?_,?_⟩
  · intro a b ab
    simpa using (h.arc (e.symm a) (e.symm b) (fun eq => ab (e.symm.injective eq))).symm
  · intro k
    simpa using (h.same (e.symm k)).symm
  · intro k
    simpa only [e.apply_symm_apply, ← C.difference_card_eq D] using (h.balance (e.symm k)).symm

theorem ShortAlignment.keep {C D : WeightedCopy A Q w} {e : I ≃ I} {i j k : I}
    (h : ShortAlignment C D e i j) (ki : k ≠ i) {x : V} (hx : x ∈ C.part k) :
    x ∈ D.carrier := by
  exact C.weighted_keep_of_concentration D h.lose ki hx

theorem ShortAlignment.fibre {C D : WeightedCopy A Q w} {e : I ≃ I} {i j k : I}
    (h : ShortAlignment C D e i j) {x : V} (hx : x ∈ C.part k) (hxD : x ∈ D.carrier) :
    x ∈ D.part (e k) := by
  exact (Finset.mem_inter.mp ((h.same k) ▸ Finset.mem_inter.mpr ⟨hx,hxD⟩)).1

theorem ShortAlignment.direction {C D : WeightedCopy A Q w} {e : I ≃ I} {i j a k : I}
    (h : ShortAlignment C D e i j) (aj : e a = j) (ka : k ≠ a)
    {v x : V} (hv : v ∈ D.carrier \ C.carrier)
    (hx : x ∈ C.part k) (hxD : x ∈ D.carrier) :
    (A v x ↔ Q a k) ∧ (A x v ↔ Q k a) := by
  have vj : v ∈ D.part (e a) := aj.symm ▸ h.gain hv
  have xj := h.fibre hx hxD
  have ne : e k ≠ e a := fun e' => ka (e.injective e')
  exact ⟨(D.cross _ _ ne.symm _ vj _ xj).trans (h.arc a k ka.symm).symm,
    (D.cross _ _ ne _ xj _ vj).trans (h.arc k a ka).symm⟩

end WeightedCopy

variable [Fintype V]

omit [DecidableEq I] in
theorem weighted_overlap_survives (C D : WeightedCopy A Q w)
    (short : C.carrierᶜ.card < w k) :
    C.Survives (C.carrier ∩ D.carrier) k := by
  classical
  by_contra hn
  have sub : C.part k ⊆ C.carrier \ D.carrier := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨C.part_subset k hx,?_⟩
    intro hd
    exact hn ⟨x,Finset.mem_inter.mpr ⟨C.part_subset k hx,hd⟩,hx⟩
  have le := Finset.card_le_card sub
  rw [C.size,C.difference_card_eq D] at le
  have sub' : D.carrier \ C.carrier ⊆ C.carrierᶜ :=
    fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  exact (not_le_of_gt short) (le.trans (Finset.card_le_card sub'))

theorem exists_short_alignment (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (rules : GeneralWeightedCoreRules A Q w)
    (C D : WeightedCopy A Q w) (hs : ∀ k, C.carrierᶜ.card < w k) :
    ∃ (e : I ≃ I) (i j : I), WeightedCopy.ShortAlignment C D e i j := by
  classical
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have size : C.carrierᶜ.card = D.carrierᶜ.card := by
    rw [Finset.card_compl,Finset.card_compl,C.carrier_size,D.carrier_size]
  have C' (k : I) := weighted_overlap_survives C D (hs k)
  have D' (k : I) : D.Survives (C.carrier ∩ D.carrier) k := by
    rw [Finset.inter_comm]
    exact weighted_overlap_survives D C (size ▸ hs k)
  obtain ⟨e,i,j,arc,lose,gain,p⟩ := C.overlap_equiv_weight_balance D hQ.2 hp (prime_mixed hp hq)
    (rules.outside C) (rules.outside D) C' D'
  exact ⟨e,i,j,arc,lose,gain,fun k => (p k).1,fun k => (p k).2⟩

namespace WeightedCopy

/-- A fixed outside vertex viewed through a card avoiding one of its neighbours. -/
def ShortView (C : WeightedCopy A Q w) (v : V) (a i : I) : Prop :=
  ∃ (D : WeightedCopy A Q w) (e : I ≃ I) (j : I) (x : V),
    ShortAlignment C D e i j ∧ x ∈ C.part i ∧ x ∉ D.carrier ∧
    Adj A v x ∧ v ∈ D.carrier \ C.carrier ∧ e a = j

theorem ShortView.partial_directed {C : WeightedCopy A Q w} {v : V} {a i k : I}
    (h : ShortView C v a i) (hs : ∀ k, C.carrierᶜ.card < w k) (ka : k ≠ a) :
    ∃ x ∈ C.part k, (A v x ↔ Q a k) ∧ (A x v ↔ Q k a) := by
  obtain ⟨D,e,j,y,al,hy,hyD,adj,hv,ej⟩ := h
  obtain ⟨x,hxD,hx⟩ := weighted_overlap_survives C D (hs k)
  exact ⟨x,hx,al.direction ej ka hv hx (Finset.mem_inter.mp hxD).2⟩

omit [Fintype V] in
theorem ShortView.all_other_directed {C : WeightedCopy A Q w} {v : V} {a i k : I}
    (h : ShortView C v a i) (ka : k ≠ a) (ki : k ≠ i) :
    ∀ x ∈ C.part k, (A v x ↔ Q a k) ∧ (A x v ↔ Q k a) := by
  obtain ⟨D,e,j,y,al,hy,hyD,adj,hv,ej⟩ := h
  exact fun x hx => al.direction ej ka hv hx (al.keep ki hx)

theorem view_at_neighbor (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (rules : GeneralWeightedCoreRules A Q w) (C : WeightedCopy A Q w)
    (hs : ∀ k, C.carrierᶜ.card < w k) {v x : V} {i : I}
    (hvC : v ∉ C.carrier) (hx : x ∈ C.part i) (adj : Adj A v x) :
    ∃ a, ShortView C v a i := by
  obtain ⟨D,hxD⟩ := rules.avoid x
  have hvD : v ∈ D.carrier := by
    by_contra nv
    exact rules.outside D v nv x hxD adj
  obtain ⟨e,i',j,h⟩ := exists_short_alignment hQ hp hq rules C D hs
  have eq := C.unique_part hx (h.lose (Finset.mem_sdiff.mpr ⟨C.part_subset i hx,hxD⟩))
  subst i'
  exact ⟨e.symm j,D,e,j,x,h,hx,hxD,adj,Finset.mem_sdiff.mpr ⟨hvD,hvC⟩,e.apply_symm_apply j⟩

theorem ShortView.some_neighbor_in {C : WeightedCopy A Q w} {v : V} {a i k : I}
    (h : ShortView C v a i) (hQ : Complete Q) (hs : ∀ k, C.carrierᶜ.card < w k) (ka : k ≠ a) :
    ∃ x ∈ C.part k, Adj A v x := by
  obtain ⟨x,hx,out,inc⟩ := h.partial_directed hs ka
  obtain left|right := hQ a k ka.symm
  · exact ⟨x,hx,Or.inl (out.mpr left)⟩
  · exact ⟨x,hx,Or.inr (inc.mpr right)⟩

theorem short_labels_distinct_loss (_hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) {C : WeightedCopy A Q w}
    (hs : ∀ k, C.carrierᶜ.card < w k) {v : V} {a b i j : I}
    (L : ShortView C v a i) (R : ShortView C v b j) (ij : i ≠ j) : a = b := by
  by_contra ab
  obtain ⟨k,ka,kb,diff⟩ := general_weighted_prime_separates_pair hp hq ab
  by_cases ki : k = i
  · have kj : k ≠ j := fun kj => ij (ki.symm.trans kj)
    obtain ⟨x,hx,_,inc⟩ := L.partial_directed hs ka
    exact diff (inc.symm.trans (R.all_other_directed kb kj x hx).2)
  · obtain ⟨x,hx,_,inc⟩ := R.partial_directed hs kb
    exact diff ((L.all_other_directed ka ki x hx).2.symm.trans inc)

theorem short_labels_coherent (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (rules : GeneralWeightedCoreRules A Q w)
    {C : WeightedCopy A Q w} (hs : ∀ k, C.carrierᶜ.card < w k)
    {v : V} (hvC : v ∉ C.carrier) {a b i j : I}
    (L : ShortView C v a i) (R : ShortView C v b j) : a = b := by
  by_cases ij : i = j
  · subst j
    have index : ∃ k, k ≠ a ∧ k ≠ i := by
      by_cases eq : a = i
      · subst i
        let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨k,hk⟩ := exists_ne a
        exact ⟨k,hk,hk⟩
      · obtain ⟨k,ka,ki,_⟩ := general_weighted_prime_separates_pair hp hq eq
        exact ⟨k,ka,ki⟩
    obtain ⟨k,ka,ki⟩ := index
    obtain ⟨x,hx,adj⟩ := L.some_neighbor_in hQ.2 hs ka
    obtain ⟨c,S⟩ := view_at_neighbor hQ hp hq rules C hs hvC hx adj
    exact (short_labels_distinct_loss hQ hp hq hs L S ki.symm).trans
      (short_labels_distinct_loss hQ hp hq hs R S ki.symm).symm
  · exact short_labels_distinct_loss hQ hp hq hs L R ij


theorem short_some_view (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (rules : GeneralWeightedCoreRules A Q w) (C : WeightedCopy A Q w)
    (hs : ∀ k, C.carrierᶜ.card < w k) {v : V} (hvC : v ∉ C.carrier) :
    ∃ a i, ShortView C v a i := by
  obtain ⟨x,hx⟩ := rules.active v
  have hxC : x ∈ C.carrier := by
    by_contra hn
    exact rules.outside C v hvC x hn hx
  obtain ⟨i,hi⟩ := C.mem_carrier.mp hxC
  obtain ⟨a,ha⟩ := view_at_neighbor hQ hp hq rules C hs hvC hi hx
  exact ⟨a,i,ha⟩

theorem short_view_uniform (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (rules : GeneralWeightedCoreRules A Q w) {C : WeightedCopy A Q w}
    (hs : ∀ k, C.carrierᶜ.card < w k) {v : V} (hvC : v ∉ C.carrier)
    {a i k : I} (L : ShortView C v a i) (ka : k ≠ a) :
    ∀ x ∈ C.part k, (A v x ↔ Q a k) ∧ (A x v ↔ Q k a) := by
  obtain ⟨l,lk,la,_⟩ := general_weighted_prime_separates_pair hp hq ka
  obtain ⟨y,hy,adj⟩ := L.some_neighbor_in hQ.2 hs la
  obtain ⟨b,R⟩ := view_at_neighbor hQ hp hq rules C hs hvC hy adj
  have eq := short_labels_coherent hQ hp hq rules hs hvC L R
  subst b
  exact R.all_other_directed ka lk.symm

omit [DecidableEq I] in
def BaseSymmetry (Q : I → I → Prop) (e : I ≃ I) : Prop :=
  ∀ a b, a ≠ b → (Q a b ↔ Q (e a) (e b))

omit [DecidableEq I] [Fintype I] in
theorem BaseSymmetry.trans {e f : I ≃ I}
    (he : BaseSymmetry Q e) (hf : BaseSymmetry Q f) : BaseSymmetry Q (e.trans f) :=
  fun i j ne => (he i j ne).trans (hf (e i) (e j) (fun h => ne (e.injective h)))

theorem short_view_descends (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (rules : GeneralWeightedCoreRules A Q w) {C : WeightedCopy A Q w}
    (hs : ∀ k, C.carrierᶜ.card < w k) {v : V} (hvC : v ∉ C.carrier)
    {a i k : I} (L : ShortView C v a i) (ka : k ≠ a) :
    ∃ e : I ≃ I, BaseSymmetry Q e ∧ w (e k) < w k := by
  obtain ⟨x,hx,adj⟩ := L.some_neighbor_in hQ.2 hs ka
  obtain ⟨b,R⟩ := view_at_neighbor hQ hp hq rules C hs hvC hx adj
  have eq := short_labels_coherent hQ hp hq rules hs hvC L R
  subst b
  obtain ⟨D,e,j,y,al,hy,hyD,adj',hv',ej⟩ := R
  refine ⟨e,al.arc,?_⟩
  have ne : e k ≠ j := fun h => ka (e.injective (h.trans ej.symm))
  have bal := al.balance k
  rw [ite_eq_right ne,ite_eq_left rfl,Nat.add_zero] at bal
  have mpos : 0 < (C.carrier \ D.carrier).card :=
    Finset.card_pos.mpr ⟨y,Finset.mem_sdiff.mpr ⟨C.part_subset k hy,hyD⟩⟩
  omega

theorem short_view_minimum (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (rules : GeneralWeightedCoreRules A Q w) {C : WeightedCopy A Q w}
    (hs : ∀ k, C.carrierᶜ.card < w k) {v : V} (hvC : v ∉ C.carrier)
    {a i : I} (L : ShortView C v a i) :
    (∀ k, ∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = a) ∧
    (∀ k, k ≠ a → w a < w k) := by
  classical
  have reach (k : I) : (∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = a) ∧ w a ≤ w k := by
    let S : Finset I := Finset.univ.filter (fun x => ∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = x)
    have mem (x : I) : x ∈ S ↔ ∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = x := by simp [S]
    have kin : k ∈ S := (mem k).mpr ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,rfl⟩
    obtain ⟨b,hb,minim⟩ := Finset.exists_min_image S w ⟨k,kin⟩
    obtain ⟨e,he,eb⟩ := (mem b).mp hb
    have eq : b = a := by
      by_contra ba
      obtain ⟨f,hf,lt⟩ := short_view_descends hQ hp hq rules hs hvC L ba
      have fm : f b ∈ S := (mem (f b)).mpr ⟨e.trans f,he.trans hf,by simpa only [Equiv.trans_apply] using congrArg f eb⟩
      exact (not_lt_of_ge (minim (f b) fm)) lt
    exact ⟨⟨e,he,eb.trans eq⟩,eq ▸ minim k kin⟩
  refine ⟨fun k => (reach k).1,fun k ka => ?_⟩
  obtain ⟨e,_,he⟩ := short_view_descends hQ hp hq rules hs hvC L ka
  exact ((reach (e k)).2).trans_lt he

theorem short_residue_weight_shape (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (rules : GeneralWeightedCoreRules A Q w)
    (C : WeightedCopy A Q w) (ht : 0 < C.carrierᶜ.card)
    (hs : ∀ k, C.carrierᶜ.card < w k) :
    ∃ h : I, (∀ k, ∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = h) ∧
      (∀ k, k ≠ h → w k = w h + C.carrierᶜ.card) ∧
      (∀ v ∉ C.carrier, ∀ k ≠ h, ∀ x ∈ C.part k,
        (A v x ↔ Q h k) ∧ (A x v ↔ Q k h)) := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_pos.mp ht
  have hvC := Finset.mem_compl.mp hv
  obtain ⟨h,i,L⟩ := short_some_view hQ hp hq rules C hs hvC
  obtain ⟨orbit,low⟩ := short_view_minimum hQ hp hq rules hs hvC L
  have minUnique (D : WeightedCopy A Q w) (z : V) (hzD : z ∉ D.carrier)
      (hsD : ∀ k, D.carrierᶜ.card < w k) {a i : I} (T : ShortView D z a i) : a = h := by
    have alt := (short_view_minimum hQ hp hq rules hsD hzD T).2
    by_contra neq
    exact (not_lt_of_ge (low a neq).le) (alt h (fun e => neq e.symm))
  have cross (z : V) (hz : z ∉ C.carrier) (k : I) (kh : k ≠ h) (x : V) (hx : x ∈ C.part k) :
      (A z x ↔ Q h k) ∧ (A x z ↔ Q k h) := by
    obtain ⟨a,j,J⟩ := short_some_view hQ hp hq rules C hs hz
    have eq := minUnique C z hz hs J
    subst a
    exact short_view_uniform hQ hp hq rules hs hz J kh x hx
  refine ⟨h,orbit,?_,cross⟩
  intro k kh
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact (Nat.zero_le _).trans_lt (hs k))
  obtain ⟨D,hxD⟩ := rules.avoid x
  have all (z : V) (hz : z ∉ C.carrier) : Adj A z x := by
    have ⟨out,inc⟩ := cross z hz k kh x hx
    rcases hQ.2 h k kh.symm with e|e
    · exact Or.inl (out.mpr e)
    · exact Or.inr (inc.mpr e)
  have enters (z : V) (hz : z ∉ C.carrier) : z ∈ D.carrier := by
    by_contra hn
    exact rules.outside D z hn x hxD (all z hz)
  have gain_eq : D.carrier \ C.carrier = C.carrierᶜ := by
    ext z
    constructor
    · exact fun hz => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2
    · intro hz
      have nn := Finset.mem_compl.mp hz
      exact Finset.mem_sdiff.mpr ⟨enters _ nn,nn⟩
  have mass : (C.carrier \ D.carrier).card = C.carrierᶜ.card := by
    rw [C.difference_card_eq D,gain_eq]
  have size : C.carrierᶜ.card = D.carrierᶜ.card := by
    rw [Finset.card_compl,Finset.card_compl,C.carrier_size,D.carrier_size]
  obtain ⟨e,k',j,al⟩ := exists_short_alignment hQ hp hq rules C D hs
  have eq := C.unique_part hx (al.lose (Finset.mem_sdiff.mpr ⟨C.part_subset k hx,hxD⟩))
  subst k'
  have hvD := enters v hvC
  have adj := all v hvC
  have V₁ : ShortView C v (e.symm j) k :=
    ⟨D,e,j,x,al,hx,hxD,adj,Finset.mem_sdiff.mpr ⟨hvD,hvC⟩,e.apply_symm_apply j⟩
  have V₂ : ShortView D x (e k) j :=
    ⟨C,e.symm,k,v,al.rev,al.gain (Finset.mem_sdiff.mpr ⟨hvD,hvC⟩),hvC,adj.symm,
      Finset.mem_sdiff.mpr ⟨C.part_subset k hx,hxD⟩,e.symm_apply_apply k⟩
  have ep : e.symm j = h := minUnique C v hvC hs V₁
  have eq : e k = h := minUnique D x hxD (fun k => size ▸ hs k) V₂
  have ne : e k ≠ j := fun h' => kh (by rw [← ep]; exact e.injective (by simpa only [e.apply_symm_apply] using h'))
  have bal := al.balance k
  rw [ite_eq_right ne,ite_eq_left rfl,Nat.add_zero,eq,mass] at bal
  exact bal


structure ShortBlockSystem (A : V → V → Prop) (Q : I → I → Prop) (s : ℕ) where
  B : I → Finset V
  size : ∀ i, (B i).card = s
  covers : ∀ x, ∃ i, x ∈ B i
  unique : ∀ {i j x}, x ∈ B i → x ∈ B j → i = j
  cross : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, (A x y ↔ Q i j)

theorem short_residue_has_blocks (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (rules : GeneralWeightedCoreRules A Q w)
    (C : WeightedCopy A Q w) (ht : 0 < C.carrierᶜ.card)
    (hs : ∀ k, C.carrierᶜ.card < w k) :
    ∃ (h : I) (_P : ShortBlockSystem A Q (w h + C.carrierᶜ.card)),
      (∀ k, ∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = h) ∧
      (∀ k, k ≠ h → w k = w h + C.carrierᶜ.card) := by
  classical
  obtain ⟨h,orbit,weights,dir⟩ := short_residue_weight_shape hQ hp hq rules C ht hs
  let B i := if i=h then C.part i ∪ C.carrierᶜ else C.part i
  have Bmem (i : I) (x : V) : x ∈ B i ↔ x ∈ C.part i ∨ (i = h ∧ x ∉ C.carrier) := by
    by_cases e : i = h
    · simp [B,e]
    · simp [B,e]
  have Fsz (i : I) : (B i).card = w h + C.carrierᶜ.card := by
    by_cases e : i = h
    · subst i
      rw [show B h = C.part h ∪ C.carrierᶜ by simp [B],
        Finset.card_union_of_disjoint, C.size]
      exact Finset.disjoint_left.mpr (fun x hx hh => Finset.mem_compl.mp hh (C.part_subset h hx))
    · simpa only [B,ite_eq_right e,C.size] using weights i e
  have cover (x : V) : ∃ i, x ∈ B i := by
    by_cases hx : x ∈ C.carrier
    · obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
      exact ⟨i,(Bmem ..).mpr (Or.inl hi)⟩
    · exact ⟨h,(Bmem ..).mpr (Or.inr ⟨rfl,hx⟩)⟩
  have uniq {i j : I} {x : V} (hx : x ∈ B i) (hy : x ∈ B j) : i = j := by
    rcases (Bmem i x).mp hx with hx|⟨ih,hx⟩ <;> rcases (Bmem j x).mp hy with hy|⟨jh,hy⟩
    · exact C.unique_part hx hy
    · exact (hy (C.part_subset i hx)).elim
    · exact (hx (C.part_subset j hy)).elim
    · exact ih.trans jh.symm
  have cross (i j : I) (ij : i ≠ j) (x : V) (hx : x ∈ B i) (y : V) (hy : y ∈ B j) :
      A x y ↔ Q i j := by
    rcases (Bmem i x).mp hx with xOld|⟨ih,xMiss⟩ <;> rcases (Bmem j y).mp hy with yOld|⟨jh,yMiss⟩
    · exact C.cross i j ij x xOld y yOld
    · subst j
      exact (dir y yMiss i ij x xOld).2
    · subst i
      exact (dir x xMiss j ij.symm y yOld).1
    · exact (ij (ih.trans jh.symm)).elim
  exact ⟨h,⟨B,Fsz,cover,uniq,cross⟩,orbit,weights⟩

omit [DecidableEq I] [Fintype I] in
theorem BaseSymmetry.symm {e : I ≃ I} (he : BaseSymmetry Q e) :
    BaseSymmetry Q e.symm := by
  intro i j ij
  have ne : e.symm i ≠ e.symm j := fun h => ij (e.symm.injective h)
  simpa only [e.apply_symm_apply] using (he _ _ ne).symm

theorem ShortBlockSystem.copy_omitting {u t : ℕ} (P : ShortBlockSystem A Q (u+t))
    {h i : I} (e : I ≃ I) (he : BaseSymmetry Q e) (ei : e i = h) (wh : w h = u)
    (weights : ∀ j, j ≠ h → w j = u+t)
    (U : Finset V) (sU : U ⊆ P.B i) (cU : U.card = t) :
    ∃ C : WeightedCopy A Q w, C.carrier = Uᶜ := by
  classical
  let D : WeightedCopy A Q w :=
    { part := fun j => P.B (e.symm j) \ U
      size := by
        intro j
        have ih : e.symm h = i := e.symm_apply_eq.mpr ei.symm
        by_cases eh : j = h
        · subst j
          rw [ih,Finset.card_sdiff_of_subset sU,P.size,cU,wh]
          omega
        · have dis : Disjoint (P.B (e.symm j)) U := by
            refine Finset.disjoint_left.mpr (fun x hx hU => ?_)
            have eq := P.unique hx (sU hU)
            exact eh (by rw [← ei,← eq,e.apply_symm_apply])
          rw [Finset.sdiff_eq_self_of_disjoint dis,P.size,weights _ eh]
      disjoint := by
        intro j k jk
        exact Finset.disjoint_left.mpr (fun x hx hy =>
          jk (e.symm.injective (P.unique (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1)))
      cross := by
        intro j k jk x hx y hy
        have ne : e.symm j ≠ e.symm k := fun h => jk (e.symm.injective h)
        exact (P.cross _ _ ne x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1).trans
          (he.symm j k jk).symm }
  refine ⟨D,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := D.mem_carrier.mp hx
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
  · intro hx
    obtain ⟨j,hj⟩ := P.covers x
    apply D.mem_carrier.mpr
    refine ⟨e j,?_⟩
    change x ∈ P.B (e.symm (e j)) \ U
    exact Finset.mem_sdiff.mpr ⟨by simpa only [e.symm_apply_apply] using hj,Finset.mem_compl.mp hx⟩

theorem ShortBlockSystem.independent {u t : ℕ} (P : ShortBlockSystem A Q (u+t))
    (hA : Oriented A) (rules : GeneralWeightedCoreRules A Q w) (ht : 2 ≤ t)
    {h : I} (wh : w h = u) (weights : ∀ j, j ≠ h → w j = u+t)
    (orbit : ∀ i, ∃ e : I ≃ I, BaseSymmetry Q e ∧ e i = h)
    {i : I} {x y : V} (hx : x ∈ P.B i) (hy : y ∈ P.B i) : ¬ Adj A x y := by
  classical
  by_cases ne : x = y
  · subst y
    exact fun h => h.elim (hA.1 x) (hA.1 x)
  obtain ⟨e,he,ei⟩ := orbit i
  let U₀ : Finset V := {x,y}
  have sub : U₀ ⊆ P.B i := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have size : U₀.card = 2 := by simp [U₀,ne]
  have need : t-2 ≤ (P.B i \ U₀).card := by
    rw [Finset.card_sdiff_of_subset sub,P.size,size]
    omega
  obtain ⟨U,hU,cU⟩ := Finset.exists_subset_card_eq need
  have hdis : Disjoint U₀ U :=
    Finset.disjoint_left.mpr (fun z hz h' => (Finset.mem_sdiff.mp (hU h')).2 hz)
  have sub2 : U₀ ∪ U ⊆ P.B i :=
    Finset.union_subset sub (fun z hz => (Finset.mem_sdiff.mp (hU hz)).1)
  have c2 : (U₀ ∪ U).card = t := by
    rw [Finset.card_union_of_disjoint hdis,size,cU]
    omega
  obtain ⟨D,hD⟩ := P.copy_omitting e he ei wh weights _ sub2 c2
  have xO : x ∉ D.carrier := by
    rw [hD]
    exact fun hx => (Finset.mem_compl.mp hx) (Finset.mem_union.mpr (Or.inl (by simp [U₀])))
  have yO : y ∉ D.carrier := by
    rw [hD]
    exact fun hy => (Finset.mem_compl.mp hy) (Finset.mem_union.mpr (Or.inl (by simp [U₀])))
  exact rules.outside D x xO y yO

theorem short_residue_core_decomposition (hA : Oriented A) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (rules : GeneralWeightedCoreRules A Q w)
    (C : WeightedCopy A Q w) (ht : 0 < C.carrierᶜ.card)
    (hs : ∀ k, C.carrierᶜ.card < w k) :
    ∃ (h : I) (P : ShortBlockSystem A Q (w h + C.carrierᶜ.card)),
      (∀ k, ∃ e : I ≃ I, BaseSymmetry Q e ∧ e k = h) ∧
      (∀ k, k ≠ h → w k = w h + C.carrierᶜ.card) ∧
      (2 ≤ C.carrierᶜ.card → ∀ i x y, x ∈ P.B i → y ∈ P.B i → ¬ Adj A x y) := by
  obtain ⟨h,P,orb,wei⟩ := short_residue_has_blocks hQ hp hq rules C ht hs
  exact ⟨h,P,orb,wei,fun ht i _ _ hx hy => P.independent hA rules ht rfl wei orb hx hy⟩

end WeightedCopy
end OrientedBlowup

#print axioms OrientedBlowup.WeightedCopy.short_residue_weight_shape
#print axioms OrientedBlowup.WeightedCopy.short_residue_core_decomposition
