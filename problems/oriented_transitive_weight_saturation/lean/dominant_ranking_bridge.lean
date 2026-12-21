module

public import problems.oriented_transitive_weight_saturation.lean.dominant_ranking_roles

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {q : ℕ} {w : Fin q → ℕ}

theorem dominant_pair_of_transfer (hA : Oriented A) (C D : OrderedWeightedCopy A w)
    {h i j : Fin q} (dom : ∀ l, l ≠ h → w l < w h) (ij : i < j)
    (neq : C.part h ≠ D.part h)
    (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gain : D.carrier \ C.carrier ⊆ D.part j) : DominantPairBridge C D h := by
  classical
  obtain ⟨ih,hj⟩ := ordered_transfer_big_between hA C D lost gain ij neq
  have sm := ordered_transfer_small C D dom lost gain (ne_of_lt ij)
  have cut := ordered_transfer_cuts hA C D ih hj sm lost gain
  have upper {E : OrderedWeightedCopy A w} {x : V} (hx : x ∈ E.part h) :
      x ∈ orderedPrefix E (h.val+1) := (orderedPart_iff E h x).mp hx |>.1
  have notleft {E : OrderedWeightedCopy A w} {x : V} (hx : x ∈ E.part h) :
      x ∉ orderedPrefix E h.val := (orderedPart_iff E h x).mp hx |>.2
  have noleft {E : OrderedWeightedCopy A w} {l : Fin q} (le : h ≤ l)
      {x : V} (hx : x ∈ E.part l) : x ∉ orderedPrefix E h.val := by
    intro hL
    obtain ⟨a,lt,ha⟩ := (orderedPrefix_mem E).mp hL
    have e := congrArg Fin.val (E.unique_part ha hx)
    omega
  have inupper {E : OrderedWeightedCopy A w} {l : Fin q} (le : l ≤ h)
      {x : V} (hx : x ∈ E.part l) : x ∈ orderedPrefix E (h.val+1) :=
    (orderedPrefix_mem E).mpr ⟨l,by omega,hx⟩
  have loss (x : V) (xC : x ∈ C.carrier) (xD : x ∉ D.carrier) : x ∈ C.part i :=
    lost (Finset.mem_sdiff.mpr ⟨xC,xD⟩)
  have entry (x : V) (xD : x ∈ D.carrier) (xC : x ∉ C.carrier) : x ∈ D.part j :=
    gain (Finset.mem_sdiff.mpr ⟨xD,xC⟩)
  have oldR (x : V) (hc : x ∈ C.carrier) (nu : x ∉ orderedPrefix C (h.val+1)) :
      x ∈ D.carrier := by
    by_contra hn
    exact nu (inupper ih (loss x hc hn))
  have entrant_notL {x : V} (hd : x ∈ D.carrier) (nc : x ∉ C.carrier) :
      x ∉ orderedPrefix D h.val := noleft hj (entry x hd nc)
  have lossBig {x : V} (a : dominantRole C h x = .big)
      (b : dominantRole D h x = .omit) : i = h :=
    (C.unique_part ((dominantRole_big C h x).mp a)
      (loss x (C.part_subset h ((dominantRole_big C h x).mp a)) ((dominantRole_omit D h x).mp b))).symm
  have entryBig {x : V} (a : dominantRole C h x = .omit)
      (b : dominantRole D h x = .big) : j = h :=
    (D.unique_part ((dominantRole_big D h x).mp b)
      (entry x (D.part_subset h ((dominantRole_big D h x).mp b)) ((dominantRole_omit C h x).mp a))).symm
  have leftEq (e : i = h) (y : V) :
      dominantRole C h y = .left ↔ dominantRole D h y = .left := by
    rw [dominantRole_left,dominantRole_left]
    have eqL := ordered_overlap_equal_at_rank C D hA lost gain h.val (by omega)
    constructor
    · intro hy
      have hyC := orderedPrefix_subset C _ hy
      have hyD : y ∈ D.carrier := by
        by_contra hn
        exact (noleft (by omega : h ≤ i) (loss y hyC hn)) hy
      have hx : y ∈ orderedPrefix D h.val ∩ C.carrier := by
        rw [← eqL]; exact Finset.mem_inter.mpr ⟨hy,hyD⟩
      exact (Finset.mem_inter.mp hx).1
    · intro hy
      have hyD := orderedPrefix_subset D _ hy
      have hyC : y ∈ C.carrier := by
        by_contra hn
        exact entrant_notL hyD hn hy
      have hx : y ∈ orderedPrefix C h.val ∩ D.carrier := by
        rw [eqL]; exact Finset.mem_inter.mpr ⟨hy,hyC⟩
      exact (Finset.mem_inter.mp hx).1
  have rightEq (e : j = h) (y : V) :
      dominantRole C h y = .right ↔ dominantRole D h y = .right := by
    rw [dominantRole_right,dominantRole_right]
    have eqU := ordered_overlap_equal_at_rank C D hA lost gain (h.val+1) (by omega)
    constructor
    · rintro ⟨hc,nc⟩
      have hd := oldR y hc nc
      refine ⟨hd,?_⟩
      intro hu
      have hy : y ∈ orderedPrefix C (h.val+1) ∩ D.carrier := by
        rw [eqU]; exact Finset.mem_inter.mpr ⟨hu,hc⟩
      exact nc (Finset.mem_inter.mp hy).1
    · rintro ⟨hd,nd⟩
      have hc : y ∈ C.carrier := by
        by_contra hn
        exact nd (inupper (by omega : j ≤ h) (entry y hd hn))
      refine ⟨hc,?_⟩
      intro hu
      have hy : y ∈ orderedPrefix D (h.val+1) ∩ C.carrier := by
        rw [← eqU]; exact Finset.mem_inter.mpr ⟨hu,hd⟩
      exact nd (Finset.mem_inter.mp hy).1
  have steps (x : V) : LargeRole.Step (dominantRole C h x) (dominantRole D h x) := by
    cases ex : dominantRole C h x with
    | left =>
      have xl := (dominantRole_left C h x).mp ex
      change dominantRole D h x = .left ∨ dominantRole D h x = .omit
      by_cases xd : x ∈ D.carrier
      · exact Or.inl ((dominantRole_left D h x).mpr
          (Finset.mem_inter.mp (cut.left_mono (Finset.mem_inter.mpr ⟨xl,xd⟩))).1)
      · exact Or.inr ((dominantRole_omit D h x).mpr xd)
    | big =>
      have xb := (dominantRole_big C h x).mp ex
      change dominantRole D h x = .big ∨ dominantRole D h x = .left ∨ dominantRole D h x = .omit
      by_cases xd : x ∈ D.carrier
      · have xu := (Finset.mem_inter.mp (cut.top_mono (Finset.mem_inter.mpr ⟨upper xb,xd⟩))).1
        by_cases xl : x ∈ orderedPrefix D h.val
        · exact Or.inr (Or.inl ((dominantRole_left D h x).mpr xl))
        · exact Or.inl ((dominantRole_big D h x).mpr ((orderedPart_iff D h x).mpr ⟨xu,xl⟩))
      · exact Or.inr (Or.inr ((dominantRole_omit D h x).mpr xd))
    | right =>
      obtain ⟨xc,nt⟩ := (dominantRole_right C h x).mp ex
      have xd := oldR x xc nt
      have nl : x ∉ orderedPrefix D h.val := fun hl =>
        nt (Finset.mem_inter.mp (cut.left_into_top (Finset.mem_inter.mpr ⟨hl,xc⟩))).1
      change dominantRole D h x = .right ∨ dominantRole D h x = .big
      by_cases xu : x ∈ orderedPrefix D (h.val+1)
      · exact Or.inr ((dominantRole_big D h x).mpr ((orderedPart_iff D h x).mpr ⟨xu,nl⟩))
      · exact Or.inl ((dominantRole_right D h x).mpr ⟨xd,xu⟩)
    | «omit» =>
      have nc := (dominantRole_omit C h x).mp ex
      change dominantRole D h x = .omit ∨ dominantRole D h x = .big ∨ dominantRole D h x = .right
      by_cases xd : x ∈ D.carrier
      · have nl := entrant_notL xd nc
        by_cases xu : x ∈ orderedPrefix D (h.val+1)
        · exact Or.inr (Or.inl ((dominantRole_big D h x).mpr ((orderedPart_iff D h x).mpr ⟨xu,nl⟩)))
        · exact Or.inr (Or.inr ((dominantRole_right D h x).mpr ⟨xd,xu⟩))
      · exact Or.inl ((dominantRole_omit D h x).mpr xd)
  have between (x y : V)
      (xb : dominantRole C h x = .big) (xnb : dominantRole D h x ≠ .big)
      (ynb : dominantRole C h y ≠ .big) (yb : dominantRole D h y = .big) : A x y := by
    by_cases jh : j = h
    · have nx : dominantRole D h x ≠ .omit := fun he =>
        (ne_of_lt ij) ((lossBig xb he).trans jh.symm)
      have st := steps x
      rw [xb] at st
      have xl : dominantRole D h x = .left :=
        ((show dominantRole D h x = .big ∨ dominantRole D h x = .left ∨
            dominantRole D h x = .omit from st).resolve_left xnb).resolve_right nx
      have yD := (dominantRole_big D h y).mp yb
      exact orderedPrefix_arc D ((dominantRole_left D h x).mp xl) (D.part_subset h yD) (notleft yD)
    · have ny : dominantRole C h y ≠ .omit := fun he => jh (entryBig he yb)
      have st := steps y
      have yr : dominantRole C h y = .right := by
        cases ey : dominantRole C h y with
        | big => exact (ynb ey).elim
        | left => simp [ey,yb,LargeRole.Step] at st
        | right => rfl
        | «omit» => exact (ny ey).elim
      obtain ⟨yc,nyu⟩ := (dominantRole_right C h y).mp yr
      exact orderedPrefix_arc C (upper ((dominantRole_big C h x).mp xb)) yc nyu
  refine ⟨⟨⟨steps,?_⟩,between⟩,⟨neq,?_⟩,
    fun x xb xo => leftEq (lossBig xb xo),fun x xo xb => rightEq (entryBig xo xb),?_⟩
  · intro x y xb xo yo yb
    exact (ne_of_lt ij) ((lossBig xb xo).trans (entryBig yo yb).symm)
  · intro x hx y hy
    obtain ⟨hx,hxn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy,hyn⟩ := Finset.mem_sdiff.mp hy
    exact between x y ((dominantRole_big C h x).mpr hx)
      (fun hh => hxn ((dominantRole_big D h x).mp hh))
      (fun hh => hyn ((dominantRole_big C h y).mp hh)) ((dominantRole_big D h y).mpr hy)
  · rw [C.size]
    apply lt_of_le_of_lt _ sm
    by_cases hi : i = h
    · apply Finset.card_le_card
      intro x hx
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hx
      have xb := (dominantRole_big C h x).mpr hb
      have st := steps x
      rw [xb] at st
      have DnB : dominantRole D h x ≠ .big := fun h' => hn ((dominantRole_big D h x).mp h')
      have DnL : dominantRole D h x ≠ .left := fun h' => (notleft hb)
        ((dominantRole_left C h x).mp ((leftEq hi x).mpr h'))
      have Dwo := ((show dominantRole D h x = .big ∨ dominantRole D h x = .left ∨
          dominantRole D h x = .omit from st).resolve_left DnB).resolve_left DnL
      exact Finset.mem_sdiff.mpr ⟨C.part_subset h hb,(dominantRole_omit D h x).mp Dwo⟩
    · let L := orderedPrefix C h.val ∩ D.carrier
      let R := orderedPrefix D h.val ∩ C.carrier
      have sub : C.part h \ D.part h ⊆ R \ L := by
        intro x hx
        obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hx
        have xb := (dominantRole_big C h x).mpr hb
        have st := steps x
        rw [xb] at st
        have DnB : dominantRole D h x ≠ .big := fun h' => hn ((dominantRole_big D h x).mp h')
        have DnW : dominantRole D h x ≠ .omit := fun h' => hi (lossBig xb h')
        have Dl := ((show dominantRole D h x = .big ∨ dominantRole D h x = .left ∨
          dominantRole D h x = .omit from st).resolve_left DnB).resolve_right DnW
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(dominantRole_left D h x).mp Dl,
          C.part_subset h hb⟩,fun h' => notleft hb (Finset.mem_inter.mp h').1⟩
      have massL := orderedPrefix_overlap_balance C D lost h.val
      have massR := orderedPrefix_overlap_balance D C gain h.val
      simp only [ite_eq_left (by omega : i.val < h.val)] at massL
      simp only [ite_eq_right (by omega : ¬ j.val < h.val),Nat.add_zero] at massR
      have dif := Finset.card_sdiff_add_card_inter R L
      have e : R ∩ L = L := Finset.inter_eq_right.mpr cut.left_mono
      rw [e] at dif
      change (L.card + (C.carrier \ D.carrier).card = orderedPrefixMass w h.val) at massL
      change R.card = orderedPrefixMass w h.val at massR
      exact (Finset.card_le_card sub).trans (by omega)

/-- Literal comparison in one of the two forced directions when big sets differ. -/
theorem dominant_pair_bridge (hA : Oriented A) (C D : OrderedWeightedCopy A w)
    (h : Fin q) (dom : ∀ j, j ≠ h → w j < w h)
    (oC : C.OutsideIndependent) (oD : D.OutsideIndependent)
    (sameOther : (∀ j, j ≠ h → C.part j = D.part j) → C.part h = D.part h)
    (neq : C.part h ≠ D.part h) : DominantPairBridge C D h ∨ DominantPairBridge D C h := by
  let : Nonempty (Fin q) := ⟨h⟩
  obtain ⟨i,j,lost,gain,_⟩ := C.differences_one_part D oC oD (transArc_complete q)
  have ne := ordered_transfer_ne_labels hA C D h neq sameOther lost gain
  rcases lt_or_gt_of_ne ne with ij|ij
  · exact Or.inl (dominant_pair_of_transfer hA C D dom ij neq lost gain)
  · exact Or.inr (dominant_pair_of_transfer hA D C dom ij (Ne.symm neq) gain lost)

end OrientedBlowup

#print axioms OrientedBlowup.dominant_pair_of_transfer
#print axioms OrientedBlowup.dominant_pair_bridge
