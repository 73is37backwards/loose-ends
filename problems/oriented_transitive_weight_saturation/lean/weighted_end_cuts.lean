module

public import problems.oriented_transitive_weight_saturation.lean.dominant_ranking_base
public import problems.oriented_double_weight_saturation.lean.core

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q t : ℕ} {w : Fin q → ℕ}

private theorem weightedPrefixMass_mono {i j : ℕ} (h : i ≤ j) :
    orderedPrefixMass w i ≤ orderedPrefixMass w j := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.trans_le h⟩
  · exact fun a _ _ => Nat.zero_le _

private theorem weightedPrefixMass_zero : orderedPrefixMass w 0 = 0 := by
  simp [orderedPrefixMass]

private theorem weightedPrefixMass_total : orderedPrefixMass w q = ∑ i,w i := by
  simp [orderedPrefixMass]


omit [Fintype V] in
private theorem weighted_forwardCut_nested (hA : Oriented A) {B D : Finset V}
    (hB : ForwardCut A B) (hD : ForwardCut A D) : B ⊆ D ∨ D ⊆ B := by
  classical
  by_cases he : B ⊆ D
  · exact Or.inl he
  · right
    obtain ⟨x,hxB,hxD⟩ := Finset.not_subset.mp he
    intro y hyD
    by_contra hyB
    exact hA.2 x y (hB x hxB y hyB) (hD y hyD x hxD)

omit [Fintype V] in
private theorem weighted_forwardCut_mono (hA : Oriented A) {B D : Finset V}
    (hB : ForwardCut A B) (hD : ForwardCut A D) (hc : B.card ≤ D.card) : B ⊆ D := by
  rcases weighted_forwardCut_nested hA hB hD with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hc).symm.le

omit [Fintype V] in
private theorem weighted_copy_of_cut_prefixes (hA : Oriented A) (G : Finset V)
    (P : ℕ → Finset V) (hfin : P q = G)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ q → P i ⊆ P j)
    (hcard : ∀ i : ℕ, i ≤ q → (P i).card = orderedPrefixMass w i)
    (hcut : ∀ k : ℕ, k ≤ q → ∀ x ∈ P k, ∀ y ∈ G, y ∉ P k → A x y) :
    ∃ C : OrderedWeightedCopy A w, C.carrier = G := by
  let C : OrderedWeightedCopy A w :=
    { part := fun i => P ((i : ℕ)+1) \ P (i : ℕ)
      size := by
        intro i
        rw [Finset.card_sdiff_of_subset (hmono _ _ (by omega) (by omega)),
            hcard _ (by omega), hcard _ (by omega),orderedPrefixMass_succ w i]
        omega
      disjoint := by
        intro i j hne
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨hxS,hxN⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hyS,hyN⟩ := Finset.mem_sdiff.mp hy
        rcases lt_or_gt_of_ne hne with e | e
        · exact hyN (hmono _ _ (by omega) j.isLt.le hxS)
        · exact hxN (hmono _ _ (by omega) i.isLt.le hyS)
      cross := by
        intro i j hne x hx y hy
        obtain ⟨hxS,hxN⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hyS,hyN⟩ := Finset.mem_sdiff.mp hy
        have hxG : x ∈ G := hfin ▸ hmono _ _ (by omega) (by omega) hxS
        have hyG : y ∈ G := hfin ▸ hmono _ _ (by omega) (by omega) hyS
        rcases lt_or_gt_of_ne hne with e | e
        · refine ⟨fun _ => e,fun _ => ?_⟩
          apply hcut ((i : ℕ)+1) (by omega) x hxS y hyG
          exact fun h => hyN (hmono _ _ (by omega) j.isLt.le h)
        · refine ⟨fun ha => ?_,fun hh => (not_lt_of_gt e hh).elim⟩
          exfalso
          apply hA.2 y x
          · apply hcut ((j : ℕ)+1) (by omega) y hyS x hxG
            exact fun h => hxN (hmono _ _ (by omega) i.isLt.le h)
          · exact ha }
  refine ⟨C, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := C.mem_carrier.mp hx
    exact hfin ▸ hmono _ _ (by omega) (by omega) (Finset.mem_sdiff.mp hi).1
  · rw [C.carrier_size,← hfin,hcard q le_rfl,weightedPrefixMass_total]

/-- Initial cuts of sizes s and js+t forbid a shortage larger than one.
    This is the mixed-deletion argument; no partition structure is assumed. -/
theorem weighted_transitive_cut_splice (hA : Oriented A) (h : GeneralWeightedCoreRules A (TransArc q) w)
    (hq : 2 ≤ q) (posS : 0 < orderedPrefixMass w 1)
    (hsize : Fintype.card V = (∑ i,w i)+t)
    (hc0 : ∃ B : Finset V, ForwardCut A B ∧ B.card = orderedPrefixMass w 1)
    (hcS : ∀ j : ℕ, 0 < j → j < q →
      ∃ B : Finset V, ForwardCut A B ∧ B.card = orderedPrefixMass w j+t) : t ≤ 1 := by
  classical
  by_contra hnt
  obtain ⟨B,hB,hBc⟩ := hc0
  have cutEx (j : ℕ) : ∃ D : Finset V,
      (0 < j → j < q → ForwardCut A D ∧ D.card = orderedPrefixMass w j+t) := by
    by_cases hj : 0 < j ∧ j < q
    · obtain ⟨D,hD,hDc⟩ := hcS j hj.1 hj.2
      exact ⟨D,fun _ _ => ⟨hD,hDc⟩⟩
    · exact ⟨∅,fun h1 h2 => (hj ⟨h1,h2⟩).elim⟩
  let cut : ℕ → Finset V := fun j => Classical.choose (cutEx j)
  have cutProp (j : ℕ) (hj : 0 < j) (hjq : j < q) :
      ForwardCut A (cut j) ∧ (cut j).card = orderedPrefixMass w j+t := Classical.choose_spec (cutEx j) hj hjq
  have cut1 := cutProp 1 (by omega) (by omega)
  have sub : B ⊆ cut 1 := weighted_forwardCut_mono hA hB cut1.1 (by rw [hBc,cut1.2]; omega)
  have hd : (cut 1 \ B).card = t := by
    rw [Finset.card_sdiff_of_subset sub,cut1.2,hBc]
    omega
  obtain ⟨x,hxB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨E,hE,hEc⟩ := Finset.exists_subset_card_eq (show t-1 ≤ (cut 1 \ B).card by omega)
  have hxE : x ∉ E := fun he => (Finset.mem_sdiff.mp (hE he)).2 hxB
  let U := insert x E
  have hU : U.card = t := by
    rw [Finset.card_insert_of_notMem hxE,hEc]
    omega
  have u1 : U ⊆ cut 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact sub hxB
    · exact (Finset.mem_sdiff.mp (hE hz)).1
  have cutMono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hj : j < q) : cut i ⊆ cut j := by
    have hci := cutProp i hi (by omega)
    have hcj := cutProp j (by omega) hj
    apply weighted_forwardCut_mono hA hci.1 hcj.1
    rw [hci.2,hcj.2]
    exact Nat.add_le_add_right (weightedPrefixMass_mono hij) _
  let P (k : ℕ) : Finset V := if k = 0 then ∅ else if q ≤ k then Uᶜ else cut k \ U
  have hp0 : P 0 = ∅ := by simp [P]
  have hpq : P q = Uᶜ := by simp [P,show q ≠ 0 by omega]
  have hpMid (k : ℕ) (h0 : 0 < k) (hk : k < q) : P k = cut k \ U := by
    simp [P,show k ≠ 0 by omega,show ¬ q ≤ k by omega]
  have hpUn (k : ℕ) (hk : k ≤ q) : P k ⊆ Uᶜ := by
    by_cases h0 : k = 0
    · simp [h0,hp0]
    by_cases hEq : k = q
    · simp [hEq,hpq]
    rw [hpMid k (by omega) (by omega)]
    exact fun z hz => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2

  have hpMono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ q) : P i ⊆ P j := by
    by_cases hi0 : i = 0
    · simp [hi0,hp0]
    by_cases hjq : j = q
    · rw [hjq,hpq]
      exact hpUn _ (by omega)
    rw [hpMid i (by omega) (by omega), hpMid j (by omega) (by omega)]
    intro x hx
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨cutMono i j (by omega) hij (by omega) hi,hu⟩
  have hpCard (i : ℕ) (hi : i ≤ q) : (P i).card = orderedPrefixMass w i := by
    by_cases hi0 : i = 0
    · simp [hi0,hp0,weightedPrefixMass_zero]
    by_cases hiq : i = q
    · rw [hiq,hpq,Finset.card_compl,hsize,hU,weightedPrefixMass_total]
      omega
    rw [hpMid i (by omega) (by omega),
      Finset.card_sdiff_of_subset (u1.trans (cutMono 1 i (by omega) (by omega) (by omega))),
      (cutProp i (by omega) (by omega)).2,hU]
    omega
  have hpCut (i : ℕ) (hi : i ≤ q) : ∀ x ∈ P i, ∀ y ∈ Uᶜ, y ∉ P i → A x y := by
    intro x hx y hy hyn
    by_cases hi0 : i = 0
    · have h' : x ∈ (∅ : Finset V) := by rwa [hi0,hp0] at hx
      exact (Finset.notMem_empty _ h').elim
    by_cases hiq : i = q
    · exfalso
      apply hyn
      rw [hiq,hpq]
      exact hy
    rw [hpMid i (by omega) (by omega)] at hx hyn
    exact (cutProp i (by omega) (by omega)).1 x (Finset.mem_sdiff.mp hx).1 y
      (fun hh => hyn (Finset.mem_sdiff.mpr ⟨hh,Finset.mem_compl.mp hy⟩))

  obtain ⟨C,hC⟩ := weighted_copy_of_cut_prefixes (w := w) hA Uᶜ P hpq hpMono hpCard hpCut
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  have hx : x ∉ C.carrier := by
    rw [hC,Finset.mem_compl]
    exact not_not.mpr (Finset.mem_insert_self _ _)
  have hy' : y ∉ C.carrier := by
    rw [hC,Finset.mem_compl]
    exact not_not.mpr (Finset.mem_insert_of_mem hy)
  exact h.outside C x hx y hy' (Or.inl (hB x hxB y (Finset.mem_sdiff.mp (hE hy)).2))


private theorem weighted_trans_surviving_card_lt (C : OrderedWeightedCopy A w)
    (ht : 0 < t) (hsize : Fintype.card V = (∑ i,w i)+t)
    {B : Finset V} {s : ℕ} (hBcard : B.card ≤ s) (hB : C.carrierᶜ ⊆ B) :
    (B \ C.carrierᶜ).card < s := by
  have hcard : C.carrierᶜ.card = t := by
    rw [Finset.card_compl,C.carrier_size,hsize]
    omega
  have hsub := Finset.card_le_card hB
  rw [hcard] at hsub
  rw [Finset.card_sdiff_of_subset hB,hcard]
  omega

/-- Two small opposite end cuts each supporting an avoiding card supply
    exactly the cut sizes needed for the mixed-deletion argument. -/
theorem weighted_transitive_end_cuts (hA : Oriented A) (hq : 2 ≤ q) (ht : 0 < t)
    (hsize : Fintype.card V = (∑ i,w i)+t)
    {B T : Finset V} (hb : ForwardCut A B) (htop : ForwardCut A Tᶜ)
    (hbSize : B.card ≤ w ⟨0,by omega⟩) (htSize : T.card ≤ w ⟨q-1,by omega⟩)
    (C D : OrderedWeightedCopy A w) (hbOmit : C.carrierᶜ ⊆ B) (htOmit : D.carrierᶜ ⊆ T)
    (k : ℕ) (hk0 : 0 < k) (hkq : k < q) :
    (∃ L : Finset V, ForwardCut A L ∧ L.card = orderedPrefixMass w k+t) ∧
    (∃ L : Finset V, ForwardCut A L ∧ L.card = orderedPrefixMass w k) := by
  classical
  have hBsmall := weighted_trans_surviving_card_lt C ht hsize hbSize hbOmit
  have hTsmall := weighted_trans_surviving_card_lt D ht hsize htSize htOmit
  let z : Fin q := ⟨0,by omega⟩
  let l : Fin q := ⟨q-1,by omega⟩
  have left {x : V} (hx : x ∈ B) {i : Fin q} (hxi : x ∈ C.part i) : i = z := by
    by_contra hn
    have iz : z < i := by
      have hh : i.val ≠ 0 := fun h => hn (Fin.ext h)
      change 0 < i.val
      omega
    have hz : C.part z ⊆ B \ C.carrierᶜ := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨?_,fun h => Finset.mem_compl.mp h (C.part_subset z hy)⟩
      by_contra hyB
      exact hA.2 x y (hb x hx y hyB) ((C.cross z i (ne_of_lt iz) y hy x hxi).mpr iz)
    have hh := Finset.card_le_card hz
    rw [C.size] at hh
    exact (not_lt_of_ge hh) (by simpa only [z] using hBsmall)
  have right {x : V} (hx : x ∈ T) {i : Fin q} (hxi : x ∈ D.part i) : i = l := by
    by_contra hn
    have il : i < l := by
      have hh : i.val ≠ q-1 := fun h => hn (Fin.ext h)
      change i.val < q-1
      omega
    have hl : D.part l ⊆ T \ D.carrierᶜ := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨?_,fun h => Finset.mem_compl.mp h (D.part_subset l hy)⟩
      by_contra hyT
      exact hA.2 y x (htop y (Finset.mem_compl.mpr hyT) x
        (fun h => Finset.mem_compl.mp h hx)) ((D.cross i l (ne_of_lt il) x hxi y hy).mpr il)
    have hh := Finset.card_le_card hl
    rw [D.size] at hh
    exact (not_lt_of_ge hh) (by simpa only [l] using hTsmall)
  constructor
  · refine ⟨orderedPrefix C k ∪ C.carrierᶜ,?_,?_⟩
    · intro x hx y hyn
      have hy : y ∈ C.carrier := by
        by_contra hn
        exact hyn (Finset.mem_union.mpr (Or.inr (Finset.mem_compl.mpr hn)))
      have hyp : y ∉ orderedPrefix C k := fun he => hyn (Finset.mem_union.mpr (Or.inl he))
      rcases Finset.mem_union.mp hx with hx | hx
      · exact orderedPrefix_arc C hx hy hyp
      have hyB : y ∉ B := by
        intro he
        obtain ⟨i,hi⟩ := C.mem_carrier.mp hy
        have eq := left he hi
        exact hyp ((orderedPrefix_mem C).mpr ⟨i,by rw [eq]; exact hk0,hi⟩)
      exact hb x (hbOmit hx) y hyB
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
        (fun x hx hy => Finset.mem_compl.mp hy (orderedPrefix_subset C k hx))),
        orderedPrefix_card C k, Finset.card_compl,C.carrier_size,hsize]
      omega
  · refine ⟨orderedPrefix D k,?_,orderedPrefix_card D k⟩
    intro x hx y hyn
    by_cases hy : y ∈ D.carrier
    · exact orderedPrefix_arc D hx hy hyn
    have hyT := htOmit (Finset.mem_compl.mpr hy)
    obtain ⟨i,hi,hxi⟩ := (orderedPrefix_mem D).mp hx
    have hxT : x ∉ T := by
      intro he
      have eq := right he hxi
      have hlk : (l : ℕ) < k := eq ▸ hi
      change q-1 < k at hlk
      omega
    exact htop x (Finset.mem_compl.mpr hxT) y (fun he => Finset.mem_compl.mp he hyT)

/-- The ordered-atom argument needs only small first/last forward end pieces
    and admissible deletions contained in them, not an SCC API. -/
theorem weighted_transitive_two_end_pieces (hA : Oriented A) (h : GeneralWeightedCoreRules A (TransArc q) w)
    (hq : 2 ≤ q) (hs : 0 < orderedPrefixMass w 1) (hsize : Fintype.card V = (∑ i,w i)+t)
    {B T : Finset V} (hb : ForwardCut A B) (htop : ForwardCut A Tᶜ)
    (hbSize : B.card ≤ w ⟨0,by omega⟩) (htSize : T.card ≤ w ⟨q-1,by omega⟩)
    (C D : OrderedWeightedCopy A w) (hbOmit : C.carrierᶜ ⊆ B) (htOmit : D.carrierᶜ ⊆ T) :
    t ≤ 1 := by
  by_contra hn
  have cuts (k : ℕ) (hk0 : 0 < k) (hkq : k < q) :=
    weighted_transitive_end_cuts hA hq (by omega : 0 < t) hsize hb htop hbSize htSize
        C D hbOmit htOmit k hk0 hkq
  have ans := weighted_transitive_cut_splice hA h hq hs hsize
    (by simpa using (cuts 1 (by omega) (by omega)).2)
    (fun k hk0 hkq => (cuts k hk0 hkq).1)
  exact hn ans

end OrientedBlowup
#print axioms OrientedBlowup.weighted_transitive_two_end_pieces
