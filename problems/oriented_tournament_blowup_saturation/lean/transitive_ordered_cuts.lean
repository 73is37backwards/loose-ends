module

public import problems.prime_tournament_blowup_saturation.lean.main

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q s t : ℕ}

def TransArc (q : ℕ) (i j : Fin q) : Prop := i < j

/-- All host arcs point out of a forward cut. -/
def ForwardCut (A : V → V → Prop) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∉ B, A x y

omit [Fintype V] in
private theorem forwardCut_nested (hA : Oriented A) {B D : Finset V}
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
private theorem forwardCut_mono (hA : Oriented A) {B D : Finset V}
    (hB : ForwardCut A B) (hD : ForwardCut A D) (hc : B.card ≤ D.card) : B ⊆ D := by
  rcases forwardCut_nested hA hB hD with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hc).symm.le

omit [Fintype V] in
private theorem copy_of_cut_prefixes (hA : Oriented A) (G : Finset V)
    (P : ℕ → Finset V) (hfin : P q = G)
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ q → P i ⊆ P j)
    (hcard : ∀ i : ℕ, i ≤ q → (P i).card = i*s)
    (hcut : ∀ k : ℕ, k ≤ q → ∀ x ∈ P k, ∀ y ∈ G, y ∉ P k → A x y) :
    ∃ C : Copy A (TransArc q) s, C.carrier = G := by
  let C : Copy A (TransArc q) s :=
    { part := fun i => P ((i : ℕ)+1) \ P (i : ℕ)
      size := by
        intro i
        rw [Finset.card_sdiff_of_subset (hmono _ _ (by omega) (by omega)),
            hcard _ (by omega), hcard _ (by omega),Nat.add_mul,one_mul]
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
  · rw [C.carrier_size,Fintype.card_fin,← hfin,hcard q le_rfl]

/-- Initial cuts of sizes s and js+t forbid a shortage larger than one.
    This is the mixed-deletion argument; no partition structure is assumed. -/
theorem transitive_cut_splice (hA : Oriented A) (h : CoreRules A (TransArc q) s)
    (hq : 2 ≤ q) (posS : 0 < s) (hsize : Fintype.card V = q*s+t)
    (hc0 : ∃ B : Finset V, ForwardCut A B ∧ B.card = s)
    (hcS : ∀ j : ℕ, 0 < j → j < q →
      ∃ B : Finset V, ForwardCut A B ∧ B.card = j*s+t) : t ≤ 1 := by
  classical
  by_contra hnt
  obtain ⟨B,hB,hBc⟩ := hc0
  have cutEx (j : ℕ) : ∃ D : Finset V,
      (0 < j → j < q → ForwardCut A D ∧ D.card = j*s+t) := by
    by_cases hj : 0 < j ∧ j < q
    · obtain ⟨D,hD,hDc⟩ := hcS j hj.1 hj.2
      exact ⟨D,fun _ _ => ⟨hD,hDc⟩⟩
    · exact ⟨∅,fun h1 h2 => (hj ⟨h1,h2⟩).elim⟩
  let cut : ℕ → Finset V := fun j => Classical.choose (cutEx j)
  have cutProp (j : ℕ) (hj : 0 < j) (hjq : j < q) :
      ForwardCut A (cut j) ∧ (cut j).card = j*s+t := Classical.choose_spec (cutEx j) hj hjq
  have cut1 := cutProp 1 (by omega) (by omega)
  have sub : B ⊆ cut 1 := forwardCut_mono hA hB cut1.1 (by rw [hBc,cut1.2,one_mul]; omega)
  have hd : (cut 1 \ B).card = t := by
    rw [Finset.card_sdiff_of_subset sub,cut1.2,hBc,one_mul]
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
    apply forwardCut_mono hA hci.1 hcj.1
    rw [hci.2,hcj.2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hij) _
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
  have hpCard (i : ℕ) (hi : i ≤ q) : (P i).card = i*s := by
    by_cases hi0 : i = 0
    · simp [hi0,hp0]
    by_cases hiq : i = q
    · rw [hiq,hpq,Finset.card_compl,hsize,hU]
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

  obtain ⟨C,hC⟩ := copy_of_cut_prefixes (s := s) hA Uᶜ P hpq hpMono hpCard hpCut
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  have hx : x ∉ C.carrier := by
    rw [hC,Finset.mem_compl]
    exact not_not.mpr (Finset.mem_insert_self _ _)
  have hy' : y ∉ C.carrier := by
    rw [hC,Finset.mem_compl]
    exact not_not.mpr (Finset.mem_insert_of_mem hy)
  exact h.outside C x hx y hy' (Or.inl (hB x hxB y (Finset.mem_sdiff.mp (hE hy)).2))

end OrientedBlowup


namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {q s t : ℕ}

private def transPrefix (C : Copy A (TransArc q) s) (k : ℕ) : Finset V :=
  (Finset.univ.filter (fun i : Fin q => i.val < k)).biUnion C.part

omit [Fintype V] in
private theorem transPrefix_mem (C : Copy A (TransArc q) s) {k : ℕ} {x : V} :
    x ∈ transPrefix C k ↔ ∃ i : Fin q, i.val < k ∧ x ∈ C.part i := by
  simp [transPrefix]

omit [Fintype V] in
private theorem transPrefix_subset (C : Copy A (TransArc q) s) (k : ℕ) :
    transPrefix C k ⊆ C.carrier := by
  intro x hx
  obtain ⟨i,_,hi⟩ := (transPrefix_mem C).mp hx
  exact C.part_subset i hi

omit [Fintype V] in
private theorem transPrefix_card (C : Copy A (TransArc q) s) {k : ℕ} (hk : k ≤ q) :
    (transPrefix C k).card = k*s := by
  unfold transPrefix
  rw [Finset.card_biUnion]
  · simp [C.size,Fin.card_filter_val_lt,Nat.min_eq_right hk]
  · intro i _ j _ hij
    exact C.disjoint i j hij

omit [Fintype V] in
private theorem transPrefix_cross (C : Copy A (TransArc q) s) (k : ℕ) :
    ∀ x ∈ transPrefix C k, ∀ y ∈ C.carrier, y ∉ transPrefix C k → A x y := by
  intro x hx y hy hyn
  obtain ⟨i,hik,hi⟩ := (transPrefix_mem C).mp hx
  obtain ⟨j,hj⟩ := C.mem_carrier.mp hy
  have hjk : ¬ j.val < k := fun he => hyn ((transPrefix_mem C).mpr ⟨j,he,hj⟩)
  have ij : i < j := by omega
  exact (C.cross i j (ne_of_lt ij) x hi y hj).mpr ij

private theorem trans_surviving_card_lt (C : Copy A (TransArc q) s)
    (ht : 0 < t) (hsize : Fintype.card V = q*s+t)
    {B : Finset V} (hBcard : B.card ≤ s) (hB : C.carrierᶜ ⊆ B) :
    (B \ C.carrierᶜ).card < s := by
  have hcard : C.carrierᶜ.card = t := by
    rw [Finset.card_compl,C.carrier_size,Fintype.card_fin,hsize]
    omega
  have hsub := Finset.card_le_card hB
  rw [hcard] at hsub
  rw [Finset.card_sdiff_of_subset hB,hcard]
  omega

/-- Two small opposite end cuts each supporting an avoiding card supply
    exactly the cut sizes needed for the mixed-deletion argument. -/
theorem transitive_end_cuts (hA : Oriented A) (hq : 2 ≤ q) (ht : 0 < t)
    (hsize : Fintype.card V = q*s+t)
    {B T : Finset V} (hb : ForwardCut A B) (htop : ForwardCut A Tᶜ)
    (hbSize : B.card ≤ s) (htSize : T.card ≤ s)
    (C D : Copy A (TransArc q) s) (hbOmit : C.carrierᶜ ⊆ B) (htOmit : D.carrierᶜ ⊆ T)
    (k : ℕ) (hk0 : 0 < k) (hkq : k < q) :
    (∃ L : Finset V, ForwardCut A L ∧ L.card = k*s+t) ∧
    (∃ L : Finset V, ForwardCut A L ∧ L.card = k*s) := by
  classical
  have hBsmall := trans_surviving_card_lt C ht hsize hbSize hbOmit
  have hTsmall := trans_surviving_card_lt D ht hsize htSize htOmit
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
    omega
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
    omega
  constructor
  · refine ⟨transPrefix C k ∪ C.carrierᶜ,?_,?_⟩
    · intro x hx y hyn
      have hy : y ∈ C.carrier := by
        by_contra hn
        exact hyn (Finset.mem_union.mpr (Or.inr (Finset.mem_compl.mpr hn)))
      have hyp : y ∉ transPrefix C k := fun he => hyn (Finset.mem_union.mpr (Or.inl he))
      rcases Finset.mem_union.mp hx with hx | hx
      · exact transPrefix_cross C k x hx y hy hyp
      have hyB : y ∉ B := by
        intro he
        obtain ⟨i,hi⟩ := C.mem_carrier.mp hy
        have eq := left he hi
        exact hyp ((transPrefix_mem C).mpr ⟨i,by rw [eq]; exact hk0,hi⟩)
      exact hb x (hbOmit hx) y hyB
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
        (fun x hx hy => Finset.mem_compl.mp hy (transPrefix_subset C k hx))),
        transPrefix_card C hkq.le, Finset.card_compl,C.carrier_size,Fintype.card_fin,hsize]
      omega
  · refine ⟨transPrefix D k,?_,transPrefix_card D hkq.le⟩
    intro x hx y hyn
    by_cases hy : y ∈ D.carrier
    · exact transPrefix_cross D k x hx y hy hyn
    have hyT := htOmit (Finset.mem_compl.mpr hy)
    obtain ⟨i,hi,hxi⟩ := (transPrefix_mem D).mp hx
    have hxT : x ∉ T := by
      intro he
      have eq := right he hxi
      have hlk : (l : ℕ) < k := eq ▸ hi
      change q-1 < k at hlk
      omega
    exact htop x (Finset.mem_compl.mpr hxT) y (fun he => Finset.mem_compl.mp he hyT)

/-- The ordered-atom argument needs only small first/last forward end pieces
    and admissible deletions contained in them, not an SCC API. -/
theorem transitive_two_end_pieces (hA : Oriented A) (h : CoreRules A (TransArc q) s)
    (hq : 2 ≤ q) (hs : 0 < s) (hsize : Fintype.card V = q*s+t)
    {B T : Finset V} (hb : ForwardCut A B) (htop : ForwardCut A Tᶜ)
    (hbSize : B.card ≤ s) (htSize : T.card ≤ s)
    (C D : Copy A (TransArc q) s) (hbOmit : C.carrierᶜ ⊆ B) (htOmit : D.carrierᶜ ⊆ T) :
    t ≤ 1 := by
  by_contra hn
  have cuts (k : ℕ) (hk0 : 0 < k) (hkq : k < q) :=
    transitive_end_cuts hA hq (by omega : 0 < t) hsize hb htop hbSize htSize
        C D hbOmit htOmit k hk0 hkq
  have ans := transitive_cut_splice hA h hq hs hsize
    (by simpa using (cuts 1 (by omega) (by omega)).2)
    (fun k hk0 hkq => (cuts k hk0 hkq).1)
  exact hn ans

end OrientedBlowup


namespace OrientedBlowup

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} {s t : ℕ}

def Cycle3Arc (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

private instance : DecidableRel Cycle3Arc := fun i j => by
  unfold Cycle3Arc
  infer_instance

theorem cycle3_tournament : Tournament Cycle3Arc := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private noncomputable def cycFiber (f : V → Fin 3) (i : Fin 3) : Finset V :=
  Finset.univ.filter (fun x => f x = i)

omit [DecidableEq V] in
private theorem cycFiber_mem (f : V → Fin 3) {i : Fin 3} {x : V} :
    x ∈ cycFiber f i ↔ f x = i := by
  classical
  simp [cycFiber]

omit [Fintype V] [DecidableEq V] in
private theorem transPart_mono (hA : Oriented A) (C : Copy A (TransArc 2) s)
    {i j : Fin 2} {x y : V} (hx : x ∈ C.part i) (hy : y ∈ C.part j) (hxy : A x y) :
    i ≤ j := by
  by_contra hn
  have hh : j < i := lt_of_not_ge hn
  exact hA.2 x y hxy ((C.cross j i (ne_of_lt hh) y hy x hx).mpr hh)

omit [Fintype V] in
private theorem cycle3_not_all_in_copy (hA : Oriented A) (hs : 0 < s)
    (f : V → Fin 3) (hF : ∀ x y, Cycle3Arc (f x) (f y) → A x y)
    (C : Copy A (TransArc 2) s)
    (hAll : ∀ i : Fin 3, ∃ x ∈ C.carrier, f x = i) : False := by
  classical
  obtain ⟨x,hxc,hx⟩ := hAll 0
  obtain ⟨y,hyc,hy⟩ := hAll 1
  obtain ⟨z,hzc,hz⟩ := hAll 2
  obtain ⟨a,hxa⟩ := C.mem_carrier.mp hxc
  obtain ⟨b,hyb⟩ := C.mem_carrier.mp hyc
  obtain ⟨c,hzc'⟩ := C.mem_carrier.mp hzc
  have hab := transPart_mono hA C hxa hyb (hF x y (Or.inl ⟨hx,hy⟩))
  have hbc := transPart_mono hA C hyb hzc' (hF y z (Or.inr (Or.inl ⟨hy,hz⟩)))
  have hca := transPart_mono hA C hzc' hxa (hF z x (Or.inr (Or.inr ⟨hz,hx⟩)))
  have hba := hab.antisymm (hbc.trans hca)
  have sub : C.carrier ⊆ C.part a := by
    intro w hw
    obtain ⟨j,hj⟩ := C.mem_carrier.mp hw
    have vals : f w = 0 ∨ f w = 1 ∨ f w = 2 := by
      generalize f w = i
      fin_cases i <;> decide
    have eq : j = a := by
      rcases vals with hw0 | hw1 | hw2
      · have hb' := transPart_mono hA C hj hyb (hF w y (Or.inl ⟨hw0,hy⟩))
        have hc' := transPart_mono hA C hzc' hj (hF z w (Or.inr (Or.inr ⟨hz,hw0⟩)))
        exact (hb'.trans (hba.ge)).antisymm ((hab.trans hbc).trans hc')
      · have ha' := transPart_mono hA C hxa hj (hF x w (Or.inl ⟨hx,hw1⟩))
        have hc' := transPart_mono hA C hj hzc' (hF w z (Or.inr (Or.inl ⟨hw1,hz⟩)))
        exact (hc'.trans hca).antisymm ha'
      · have ha' := transPart_mono hA C hj hxa (hF w x (Or.inr (Or.inr ⟨hw2,hx⟩)))
        have hb' := transPart_mono hA C hyb hj (hF y w (Or.inr (Or.inl ⟨hy,hw2⟩)))
        exact ha'.antisymm (hab.trans hb')
    exact eq ▸ hj
  have hcard := Finset.card_le_card sub
  rw [C.carrier_size,C.size,Fintype.card_fin] at hcard
  omega

/-- Exceptional cyclic three atoms in the q=2 case, under the explicit
    ordered-component replacement hypothesis that an omission stays in one atom. -/
theorem transitive_two_cyclic_exception (hA : Oriented A)
    (h : CoreRules A (TransArc 2) s) (hs : 0 < s)
    (hsize : Fintype.card V = 2*s+t)
    (f : V → Fin 3) (hf : Function.Surjective f)
    (hF : ∀ x y, Cycle3Arc (f x) (f y) → A x y)
    (hOmit : ∀ C : Copy A (TransArc 2) s, ∃ i : Fin 3, ∀ x, x ∉ C.carrier → f x = i) :
    t = s ∧
    (∀ i : Fin 3, (Finset.univ.filter (fun x => f x = i)).card = s) ∧
    (∀ x y, A x y ↔ Cycle3Arc (f x) (f y)) ∧ (arcs A).card = 3*(s*s) := by
  classical
  have fullOmit (C : Copy A (TransArc 2) s) : ∃ i : Fin 3, C.carrierᶜ = cycFiber f i := by
    obtain ⟨i,hh⟩ := hOmit C
    have hi : C.carrierᶜ ⊆ cycFiber f i := fun x hx =>
      (cycFiber_mem f).mpr (hh x (Finset.mem_compl.mp hx))
    refine ⟨i,Finset.Subset.antisymm hi ?_⟩
    intro x hx
    by_contra hn
    have hxC : x ∈ C.carrier := not_not.mp (Finset.mem_compl.not.mp hn)
    apply cycle3_not_all_in_copy hA hs f hF C
    intro j
    by_cases eq : j = i
    · exact ⟨x,hxC,(cycFiber_mem f).mp hx |>.trans eq.symm⟩
    · obtain ⟨y,hy⟩ := hf j
      refine ⟨y,?_,hy⟩
      by_contra hn'
      exact eq (hy.symm.trans ((cycFiber_mem f).mp (hi (Finset.mem_compl.mpr hn'))))
  have deleteFull (i : Fin 3) : ∃ C : Copy A (TransArc 2) s, C.carrierᶜ = cycFiber f i := by
    obtain ⟨x,hx⟩ := hf i
    obtain ⟨C,hxC⟩ := h.avoid x
    obtain ⟨j,hj⟩ := fullOmit C
    have mem : x ∈ cycFiber f j := hj ▸ Finset.mem_compl.mpr hxC
    have eq : j = i := ((cycFiber_mem f).mp mem).symm.trans hx
    exact ⟨C,eq ▸ hj⟩
  have hfib (i : Fin 3) : (cycFiber f i).card = t := by
    obtain ⟨C,hC⟩ := deleteFull i
    rw [← hC,Finset.card_compl,C.carrier_size,Fintype.card_fin,hsize]
    omega
  have all : Finset.univ.biUnion (cycFiber f) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_biUnion.mpr ⟨f x,Finset.mem_univ _,(cycFiber_mem f).mpr rfl⟩
  have dis : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (cycFiber f) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (((cycFiber_mem f).mp hx).symm.trans ((cycFiber_mem f).mp hy))
  have htot : Fintype.card V = 3*t := by
    rw [← Finset.card_univ,← all,Finset.card_biUnion dis]
    simp [hfib]
  have eqst : t = s := by omega
  have hr (x y : V) : A x y ↔ Cycle3Arc (f x) (f y) := by
    constructor
    · intro hxy
      have ne : f x ≠ f y := by
        intro he
        obtain ⟨C,hC⟩ := deleteFull (f x)
        have hxC : x ∉ C.carrier := by
          have mem : x ∈ C.carrierᶜ := hC.symm ▸ (cycFiber_mem f).mpr rfl
          exact Finset.mem_compl.mp mem
        have hyC : y ∉ C.carrier := by
          have mem : y ∈ C.carrierᶜ := hC.symm ▸ (cycFiber_mem f).mpr he.symm
          exact Finset.mem_compl.mp mem
        exact h.outside C x hxC y hyC (Or.inl hxy)
      rcases cycle3_tournament.2 _ _ ne with hh | hh
      · exact hh
      · exact (hA.2 x y hxy (hF y x hh)).elim
    · exact hF x y
  have sizes (i : Fin 3) : (Finset.univ.filter (fun x => f x = i)).card = s := by
    change (cycFiber f i).card = s
    rw [hfib,eqst]
  refine ⟨eqst,sizes,hr,?_⟩
  rw [quotient_count f hr sizes,tournament_arcs cycle3_tournament,Fintype.card_fin]
  norm_num

end OrientedBlowup

