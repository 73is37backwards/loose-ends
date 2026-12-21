module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_foundation

@[expose] public section

namespace OrientedBlowup

theorem triangleArc_source_separates : ∀ i j k : Fin 3, j ≠ i → k ≠ i →
    (triangleArc i j ↔ triangleArc i k) → j = k := by decide +kernel

theorem triangleRotate_surjective (d : Fin 3) : Function.Surjective (triangleRotate d) :=
  by intro j; exact (by decide +kernel : ∀ d j, ∃ i, triangleRotate d i = j) d j

theorem triangleArc_choose_small_other : ∀ i hi : Fin 3, ∃ j, j ≠ i ∧ j ≠ hi := by decide +kernel

namespace WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}

/-- An aligned entrant in one card forbids its appearance in any full
avoidance card of a vertex from another old class. -/
theorem aligned_entrant_not_in_full_other (C D E : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    (P : AlignedReplacement C D) {j : Fin 3} (hj : j ≠ P.omitted)
    (missing : ¬ C.Survives (C.carrier ∩ E.carrier) j)
    {v : V} (hvD : v ∈ D.carrier) (hvC : v ∉ C.carrier) (hvE : v ∈ E.carrier) : False := by
  classical
  let i := P.omitted
  obtain ⟨k, ki, kj⟩ := triangleArc_third_index i j hj.symm
  obtain ⟨l, _, ce, ec, _⟩ := C.whole_loss_both E (rules.outside C) (rules.outside E) hpos missing
  have vl : v ∈ E.part l := ec ▸ Finset.mem_sdiff.mpr ⟨hvE, hvC⟩
  have kept (m : Fin 3) (hm : m ≠ j) (x : V) (hx : x ∈ C.part m) : x ∈ E.carrier := by
    by_contra hn
    exact hm (C.unique_part hx (ce ▸ Finset.mem_sdiff.mpr ⟨C.part_subset m hx, hn⟩))
  have inC_ne (m : Fin 3) (hm : m ≠ l) (x : V) (hx : x ∈ E.part m) : x ∈ C.carrier := by
    by_contra hn
    exact hm (E.unique_part hx (ec ▸ Finset.mem_sdiff.mpr ⟨E.part_subset m hx, hn⟩))
  have inE_not (m : Fin 3) (x : V) (hm : m ≠ j) (hx : x ∈ C.part m) : x ∉ E.part l := by
    intro h
    exact (Finset.mem_sdiff.mp (ec.symm ▸ h)).2 (C.part_subset m hx)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos k : 0 < (C.part k).card)
  obtain ⟨q,hq⟩ := E.mem_carrier.mp (kept k kj z hz)
  have ql : q ≠ l := fun e => inE_not k z kj hz (e ▸ hq)
  have vq := (P.directions_of_member hvD hvC hz ki).1
  have same_k (x : V) (hx : x ∈ C.part k) : x ∈ E.part q := by
    obtain ⟨p,hp⟩ := E.mem_carrier.mp (kept k kj x hx)
    have pl : p ≠ l := fun e => inE_not k x kj hx (e ▸ hp)
    have vp := (P.directions_of_member hvD hvC hx ki).1
    have e : triangleArc l p ↔ triangleArc l q :=
      (E.cross l p pl.symm v vl x hp).symm.trans
      (vp.trans (vq.symm.trans (E.cross l q ql.symm v vl z hq)))
    exact (triangleArc_source_separates l p q pl ql e) ▸ hp
  have same_i (x : V) (hx : x ∈ C.part i) : x ∈ E.part q := by
    obtain ⟨p,hp⟩ := E.mem_carrier.mp (kept i hj.symm x hx)
    have pl : p ≠ l := fun e => inE_not i x hj.symm hx (e ▸ hp)
    by_contra nq
    have pq : p ≠ q := fun e => nq (e ▸ hp)
    have e : triangleArc p q ↔ triangleArc l q :=
      (E.cross p q pq x hp z hq).symm.trans
      ((C.cross i k ki.symm x hx z hz).trans (vq.symm.trans (E.cross l q ql.symm v vl z hq)))
    exact triangleArc_opposite_towards_third p l q pl pq.symm ql e
  obtain ⟨p,pl,pq⟩ := triangleArc_third_index l q ql.symm
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [E.size]; exact hpos p : 0 < (E.part p).card)
  have xc := inC_ne p pl x hx
  obtain ⟨m,hm⟩ := C.mem_carrier.mp xc
  have mj : m ≠ j := by
    intro e
    exact missing ⟨x,Finset.mem_inter.mpr ⟨xc,E.part_subset p hx⟩,e ▸ hm⟩
  have e : m = i ∨ m = k := by
    have finite : ∀ m i j k : Fin 3, j ≠ i → k ≠ i → k ≠ j → m ≠ j → m = i ∨ m = k := by decide +kernel
    exact finite m i j k hj ki kj mj
  rcases e with rfl | rfl
  · exact pq (E.unique_part hx (same_i x hm))
  · exact pq (E.unique_part hx (same_k x hm))

theorem two_low_weight_high {s u : ℕ} {hi : Fin 3}
    (hw : ∀ k, w k = if k = hi then s else u) : w hi = s := by rw [hw]; simp

theorem two_low_weight_low {s u : ℕ} {hi j : Fin 3}
    (hw : ∀ k, w k = if k = hi then s else u) (ne : j ≠ hi) : w j = u :=
  by rw [hw]; simp [ne]

theorem two_low_weight_values {s u : ℕ} {hi : Fin 3}
    (hw : ∀ k, w k = if k = hi then s else u) (k : Fin 3) : w k = u ∨ w k = s := by
  rw [hw k]
  split_ifs <;> simp

/-- No card with positive replacement in a two-low base can keep the old
entrant type aligned to the omitted type, regardless of residue size. -/
theorem two_low_no_aligned_omission (C D : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    {s u : ℕ} (u_lt_s : u < s) {hi : Fin 3}
    (hw : ∀ k, w k = if k = hi then s else u)
    (P : AlignedReplacement C D) (nonzero : (D.carrier \ C.carrier).Nonempty) : False := by
  classical
  obtain ⟨j, ji, jl⟩ := triangleArc_choose_small_other P.omitted hi
  obtain ⟨v,hv⟩ := nonzero
  obtain ⟨hvD,hvC⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos j : 0 < (C.part j).card)
  have ⟨vb,bv⟩ := P.directions_of_member hvD hvC hb ji
  have adj : Adj A v b := by
    rcases triangleArc_complete P.omitted j ji.symm with h | h
    · exact Or.inl (vb.mpr h)
    · exact Or.inr (bv.mpr h)
  obtain ⟨E,hbE⟩ := rules.avoid b
  have hvE : v ∈ E.carrier := by
    by_contra hn
    exact rules.outside E v hn b hbE adj
  by_cases allC : ∀ k, C.Survives (C.carrier ∩ E.carrier) k
  · have allE := (C.overlap_survives_all_agrees E (rules.outside C) (rules.outside E) hpos).mp allC
    obtain ⟨d,a,c,hl,hg,bal⟩ := C.overlap_rotation_weight_balance E
      (rules.outside C) (rules.outside E) allC allE
    have lost : b ∈ C.carrier \ E.carrier := Finset.mem_sdiff.mpr ⟨C.part_subset j hb,hbE⟩
    have e := C.unique_part hb (hl lost)
    subst a
    have hbal : TriangleWeightBalance w d j c (C.carrier \ E.carrier).card := fun m => (bal m).2
    have hd : d = 0 := by
      by_contra hn
      exact jl (hbal.two_low_case u_lt_s hw hn).1
    have he := hbal.same_replacement_class_of_rotation_zero hd (Finset.card_pos.mpr ⟨b,lost⟩)
    have hrot : triangleRotate d j = c := by simpa only [hd,triangleRotate_zero] using he
    obtain ⟨R⟩ := C.aligned_of_aligned_intersections E hl (hrot.symm ▸ hg) (fun m => (bal m).1)
    obtain ⟨k,ki,kj⟩ := triangleArc_third_index P.omitted j ji.symm
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos k : 0 < (C.part k).card)
    have ea := (P.directions_of_member hvD hvC hx ki).1
    have eb := (R.directions hb hbE hvE hvC hx kj).1
    exact triangleArc_opposite_towards_third P.omitted j k ji.symm ki kj (ea.symm.trans eb)
  · push Not at allC
    obtain ⟨k,hk⟩ := allC
    have er := C.difference_eq_missing_part E (rules.outside E) hpos hk
    have eq := C.unique_part hb (er ▸ Finset.mem_sdiff.mpr ⟨C.part_subset j hb,hbE⟩)
    subst k
    exact C.aligned_entrant_not_in_full_other D E rules hpos P ji hk hvD hvC hvE

theorem two_low_small_card_whole (C E : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    {s u : ℕ} (u_lt_s : u < s) {hi : Fin 3}
    (hw : ∀ k, w k = if k = hi then s else u)
    {j : Fin 3} (jl : j ≠ hi) {b : V} (hb : b ∈ C.part j) (hbE : b ∉ E.carrier) :
    C.carrier \ E.carrier = C.part j := by
  classical
  have lost : b ∈ C.carrier \ E.carrier := Finset.mem_sdiff.mpr ⟨C.part_subset j hb,hbE⟩
  by_cases allC : ∀ k, C.Survives (C.carrier ∩ E.carrier) k
  · have allE := (C.overlap_survives_all_agrees E (rules.outside C) (rules.outside E) hpos).mp allC
    obtain ⟨d,a,c,hl,hg,bal⟩ := C.overlap_rotation_weight_balance E
      (rules.outside C) (rules.outside E) allC allE
    have e := C.unique_part hb (hl lost)
    subst a
    have hbal : TriangleWeightBalance w d j c (C.carrier \ E.carrier).card := fun m => (bal m).2
    have hd : d = 0 := by
      by_contra hn
      exact jl (hbal.two_low_case u_lt_s hw hn).1
    have ht : 0 < (C.carrier \ E.carrier).card := Finset.card_pos.mpr ⟨b,lost⟩
    have he := hbal.same_replacement_class_of_rotation_zero hd ht
    have hrot : triangleRotate d j = c := by simpa only [hd,triangleRotate_zero] using he
    obtain ⟨R⟩ := C.aligned_of_aligned_intersections E hl (hrot.symm ▸ hg) (fun m => (bal m).1)
    rw [C.difference_card_eq E] at ht
    exact (C.two_low_no_aligned_omission E rules hpos u_lt_s hw R (Finset.card_pos.mp ht)).elim
  · push Not at allC
    obtain ⟨k,hk⟩ := allC
    have er := C.difference_eq_missing_part E (rules.outside E) hpos hk
    have eq := C.unique_part hb (er ▸ lost)
    exact er.trans (congrArg C.part eq.symm)

end WeightedCopy

end OrientedBlowup


