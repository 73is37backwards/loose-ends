module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_foundation

@[expose] public section

namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}
variable {s u : ℕ} {lo : Fin 3}

theorem two_high_weight_low (hw : ∀ k, w k = if k = lo then u else s) :
    w lo = u := by rw [hw]; simp

theorem two_high_weight_high (hw : ∀ k, w k = if k = lo then u else s)
    {i : Fin 3} (ne : i ≠ lo) : w i = s := by rw [hw]; simp [ne]

theorem two_high_weight_values (hw : ∀ k, w k = if k = lo then u else s) (k : Fin 3) :
    w k = u ∨ w k = s := by
  rw [hw k]
  split_ifs <;> simp

theorem all_survive_if_difference_below_part (C D : WeightedCopy A triangleArc w)
    (hD : D.OutsideIndependent) (hpos : ∀ i, 0 < w i) {b : V} {i : Fin 3}
    (hb : b ∈ C.part i) (hbD : b ∉ D.carrier) (hs : (C.carrier \ D.carrier).card < w i) :
    ∀ k, C.Survives (C.carrier ∩ D.carrier) k := by
  classical
  intro k
  by_contra hn
  have he := C.difference_eq_missing_part D hD hpos hn
  have hk : b ∈ C.part k := he ▸ Finset.mem_sdiff.mpr ⟨C.part_subset i hb, hbD⟩
  have eq := C.unique_part hb hk
  rw [he, C.size, ← eq] at hs
  omega

/-- An avoiding card of a high vertex replaces exactly s-u vertices, and
its entrants face every retained high vertex with the old low-type incidence. -/
theorem two_high_high_card (C D : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = lo then u else s)
    (small : ∀ E : WeightedCopy A triangleArc w, (C.carrier \ E.carrier).card < s)
    {i : Fin 3} {b : V} (hi : i ≠ lo) (hb : b ∈ C.part i) (hbD : b ∉ D.carrier) :
    (C.carrier \ D.carrier).card = s-u ∧
      ∀ v ∈ D.carrier \ C.carrier, ∀ k, k ≠ lo → ∀ x ∈ C.part k ∩ D.carrier,
        (A v x ↔ triangleArc lo k) ∧ (A x v ↔ triangleArc k lo) := by
  classical
  have wi := two_high_weight_high hw hi
  have allC := C.all_survive_if_difference_below_part D (rules.outside D) hpos hb hbD
    (by rw [wi]; exact small D)
  have allD := (C.overlap_survives_all_agrees D (rules.outside C) (rules.outside D) hpos).mp allC
  obtain ⟨d,a,j,lost,gained,bal⟩ := C.overlap_rotation_weight_balance D
    (rules.outside C) (rules.outside D) allC allD
  have he : i = a := C.unique_part hb (lost (Finset.mem_sdiff.mpr ⟨C.part_subset i hb,hbD⟩))
  subst a
  let t := (C.carrier \ D.carrier).card
  have ht : 0 < t := Finset.card_pos.mpr ⟨b,Finset.mem_sdiff.mpr ⟨C.part_subset i hb,hbD⟩⟩
  have hbal : TriangleWeightBalance w d i j t := fun k => (bal k).2
  have hd : d ≠ 0 := by
    intro hz
    have hij := hbal.same_replacement_class_of_rotation_zero hz ht
    have rotate : triangleRotate d i = j := by simpa only [hz, triangleRotate_zero] using hij
    let P : AlignedReplacement C D := by
      refine ⟨d,i,lost,rotate.symm ▸ gained,fun k hki => ?_⟩
      have hC : C.part k ⊆ D.carrier := C.kept_other_parts D (rules.outside D)
        triangleArc_complete (Ne.symm hki) hb hbD
      have hD : D.part (triangleRotate d k) ⊆ C.carrier := by
        intro x hx
        by_contra hn
        have h := D.unique_part hx (gained (Finset.mem_sdiff.mpr ⟨D.part_subset _ hx,hn⟩))
        exact hki (triangleRotate_injective d (h.trans rotate.symm))
      simpa only [Finset.inter_eq_left.mpr hC, Finset.inter_eq_left.mpr hD] using (bal k).1
    have hex : (D.carrier \ C.carrier).Nonempty :=
      Finset.card_pos.mp (by rw [← C.difference_card_eq D]; exact ht)
    exact C.two_high_no_aligned_high_omission D rules hpos u_lt_s hw small P hi hex
  obtain ⟨_, _, _, htd, l, lrot, wl⟩ := hbal.two_values_nonzero
    (two_high_weight_values hw) u_lt_s hd wi (two_high_weight_low hw)
  have llo : l = lo := by
    by_contra e
    have h := two_high_weight_high hw e
    omega
  subst l
  refine ⟨htd, ?_⟩
  intro v hv k hk x hx
  have hxD := (Finset.mem_inter.mp ((bal k).1 ▸ hx)).1
  have hvD := gained hv
  have ne : j ≠ triangleRotate d k := fun e => hk (triangleRotate_injective d (e.symm.trans lrot.symm))
  exact ⟨(D.cross _ _ ne v hvD x hxD).trans (lrot ▸ triangleRotate_preserves d lo k),
    (D.cross _ _ ne.symm x hxD v hvD).trans (lrot ▸ triangleRotate_preserves d k lo)⟩

theorem two_high_low_card_aligned (C D : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = lo then u else s)
    {b : V} (hb : b ∈ C.part lo) (hbD : b ∉ D.carrier) :
    Nonempty (AlignedReplacement C D) := by
  classical
  have lost := Finset.mem_sdiff.mpr ⟨C.part_subset lo hb,hbD⟩
  by_cases allC : ∀ i, C.Survives (C.carrier ∩ D.carrier) i
  · have allD := (C.overlap_survives_all_agrees D (rules.outside C) (rules.outside D) hpos).mp allC
    obtain ⟨d,i,j,hl,hg,bal⟩ := C.overlap_rotation_weight_balance D
      (rules.outside C) (rules.outside D) allC allD
    have he := C.unique_part hb (hl lost)
    subst i
    have hbal : TriangleWeightBalance w d lo j (C.carrier \ D.carrier).card := fun k => (bal k).2
    have hd : d = 0 := by
      by_contra hn
      exact (hbal.two_high_case u_lt_s hw hn).1 rfl
    have e := hbal.same_replacement_class_of_rotation_zero hd (Finset.card_pos.mpr ⟨b,lost⟩)
    have er : triangleRotate d lo = j := by simpa only [hd, triangleRotate_zero] using e
    exact C.aligned_of_aligned_intersections D hl (er.symm ▸ hg) (fun k => (bal k).1)
  · push Not at allC
    obtain ⟨k, hk⟩ := allC
    have eq := C.difference_eq_missing_part D (rules.outside D) hpos hk
    have he := C.unique_part hb (eq ▸ lost)
    subst k
    apply C.aligned_of_whole_loss_unique_weight D hA (rules.outside C) (rules.outside D) hpos hk
    intro j h
    by_contra e
    have hu := two_high_weight_low hw
    have hs := two_high_weight_high hw e
    omega

/-- Every old-outside active vertex sees every old high vertex exactly as a
vertex of the low class, even before the global core is reconstructed. -/
theorem two_high_outside_direction (C : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = lo then u else s)
    (small : ∀ E : WeightedCopy A triangleArc w, (C.carrier \ E.carrier).card < s)
    {v : V} (hvC : v ∉ C.carrier) {k : Fin 3} (hk : k ≠ lo) {x : V} (hx : x ∈ C.part k) :
    (A v x ↔ triangleArc lo k) ∧ (A x v ↔ triangleArc k lo) := by
  classical
  obtain ⟨b, bv⟩ := rules.active v
  have hbC : b ∈ C.carrier := by
    by_contra hn
    exact rules.outside C v hvC b hn bv
  obtain ⟨i, hb⟩ := C.mem_carrier.mp hbC
  obtain ⟨D, hbD⟩ := rules.avoid b
  have hvD : v ∈ D.carrier := by
    by_contra hn
    exact rules.outside D v hn b hbD bv
  by_cases e : i = lo
  · subst i
    obtain ⟨P⟩ := C.two_high_low_card_aligned D hA rules hpos u_lt_s hw hb hbD
    exact P.directions hb hbD hvD hvC hx hk
  · have dir := (C.two_high_high_card D rules hpos u_lt_s hw small e hb hbD).2
    by_cases hki : k = i
    · obtain ⟨j, ji, jl⟩ := triangleArc_third_index i lo e
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos j : 0 < (C.part j).card)
      have hcD := C.kept_other_parts D (rules.outside D) triangleArc_complete ji.symm hb hbD hc
      have ⟨fwd, bwd⟩ := dir v (Finset.mem_sdiff.mpr ⟨hvD,hvC⟩) j jl c (Finset.mem_inter.mpr ⟨hc,hcD⟩)
      have vc : Adj A v c := by
        rcases triangleArc_complete lo j jl.symm with o | o
        · exact Or.inl (fwd.mpr o)
        · exact Or.inr (bwd.mpr o)
      obtain ⟨E, hcE⟩ := rules.avoid c
      have hvE : v ∈ E.carrier := by
        by_contra hn
        exact rules.outside E v hn c hcE vc
      have k_j : j ≠ k := fun e => ji (e.trans hki)
      have hxE := C.kept_other_parts E (rules.outside E) triangleArc_complete k_j hc hcE hx
      exact (C.two_high_high_card E rules hpos u_lt_s hw small jl hc hcE).2 v
        (Finset.mem_sdiff.mpr ⟨hvE,hvC⟩) k hk x (Finset.mem_inter.mpr ⟨hx,hxE⟩)
    · have hxD := C.kept_other_parts D (rules.outside D) triangleArc_complete (Ne.symm hki) hb hbD hx
      exact dir v (Finset.mem_sdiff.mpr ⟨hvD,hvC⟩) k hk x (Finset.mem_inter.mpr ⟨hx,hxD⟩)

theorem two_high_external_card [Fintype V] (C : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = lo then u else s)
    (small : ∀ E : WeightedCopy A triangleArc w, (C.carrier \ E.carrier).card < s) :
    C.carrierᶜ.card = s-u := by
  classical
  obtain ⟨i, hi⟩ := exists_ne lo
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos i : 0 < (C.part i).card)
  obtain ⟨D, hbD⟩ := rules.avoid b
  have eq : C.carrierᶜ = D.carrier \ C.carrier := by
    ext x
    rw [Finset.mem_compl, Finset.mem_sdiff]
    refine ⟨fun hx => ⟨?_,hx⟩, And.right⟩
    have ib := C.two_high_outside_direction hA rules hpos u_lt_s hw small hx hi hb
    have adj : Adj A x b := by
      rcases triangleArc_complete lo i hi.symm with h | h
      · exact Or.inl (ib.1.mpr h)
      · exact Or.inr (ib.2.mpr h)
    by_contra h
    exact rules.outside D x h b hbD adj
  rw [eq, ← C.difference_card_eq D]
  exact (C.two_high_high_card D rules hpos u_lt_s hw small hi hb hbD).1

theorem difference_card_lt_of_residue_lt [Fintype V] (C D : WeightedCopy A triangleArc w)
    (ht : C.carrierᶜ.card < s) : (C.carrier \ D.carrier).card < s := by
  classical
  have eq : D.carrierᶜ.card = C.carrierᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, C.carrier_size, D.carrier_size]
  have sub : C.carrier \ D.carrier ⊆ D.carrierᶜ :=
    fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  exact (Finset.card_le_card sub).trans_lt (eq.symm ▸ ht)

/-- Under the small-residue hypothesis, the active host is spanned by three
equal-sized parts with all cross arcs directed cyclically. The third part is
the old low class plus every outside vertex. Internal arcs are not asserted. -/
theorem two_high_balanced_cover [Fintype V] (C : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = lo then u else s)
    (residue : C.carrierᶜ.card < s) :
    ∃ B : WeightedCopy A triangleArc (fun _ => s), B.carrier = Finset.univ ∧
      (∀ k ≠ lo, B.part k = C.part k) ∧ B.part lo = C.part lo ∪ C.carrierᶜ := by
  classical
  have small (E : WeightedCopy A triangleArc w) := C.difference_card_lt_of_residue_lt E residue
  have ce := C.two_high_external_card hA rules hpos u_lt_s hw small
  let p (k : Fin 3) := if k = lo then C.part k ∪ C.carrierᶜ else C.part k
  have mem (k : Fin 3) (x : V) :
      x ∈ p k ↔ x ∈ C.part k ∨ (k = lo ∧ x ∉ C.carrier) := by
    by_cases h : k = lo <;> simp [p,h]
  let B : WeightedCopy A triangleArc (fun _ => s) := by
    refine ⟨p,?_,?_,?_⟩
    · intro k
      by_cases e : k = lo
      · subst k
        have dis : Disjoint (C.part lo) C.carrierᶜ := by
          rw [Finset.disjoint_left]
          intro x hx hn
          exact (Finset.mem_compl.mp hn) (C.part_subset lo hx)
        simp [p,Finset.card_union_of_disjoint dis,C.size,two_high_weight_low hw,ce,
          Nat.add_sub_of_le u_lt_s.le]
      · simp [p,e,C.size,two_high_weight_high hw e]
    · intro k l ne
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases (mem k x).mp hx with hx | ⟨ek,hx⟩ <;> rcases (mem l x).mp hy with hy | ⟨el,hy⟩
      · exact ne (C.unique_part hx hy)
      · exact hy (C.part_subset k hx)
      · exact hx (C.part_subset l hy)
      · exact ne (ek.trans el.symm)
    · intro k l ne x hx y hy
      rcases (mem k x).mp hx with ox | ⟨ek,nx⟩ <;> rcases (mem l y).mp hy with oy | ⟨el,ny⟩
      · exact C.cross k l ne x ox y oy
      · subst l
        exact (C.two_high_outside_direction hA rules hpos u_lt_s hw small ny ne ox).2
      · subst k
        exact (C.two_high_outside_direction hA rules hpos u_lt_s hw small nx ne.symm oy).1
      · exact (ne (ek.trans el.symm)).elim
  refine ⟨B, ?_, ?_, by change p lo = _; simp [p]⟩
  · ext x
    simp only [Finset.mem_univ, iff_true]
    by_cases h : x ∈ C.carrier
    · obtain ⟨k, hk⟩ := C.mem_carrier.mp h
      exact B.mem_carrier.mpr ⟨k,(mem k x).mpr (Or.inl hk)⟩
    · exact B.mem_carrier.mpr ⟨lo,(mem lo x).mpr (Or.inr ⟨rfl,h⟩)⟩
  · intro k ne
    change p k = _
    simp [p, ne]

end OrientedBlowup.WeightedCopy



