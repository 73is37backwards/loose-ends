module

public import problems.oriented_weighted_triangle_saturation.lean.weight_cases_and_cuts

@[expose] public section

namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}

theorem difference_eq_missing_part (C D : WeightedCopy A triangleArc w)
    (hD : D.OutsideIndependent) (hw : ∀ i, 0 < w i) {i : Fin 3}
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i) :
    C.carrier \ D.carrier = C.part i := by
  obtain ⟨j, hj⟩ := C.difference_one_part D hD triangleArc_complete
  have eq : i = j := by
    by_contra e
    exact hi (C.survives_of_diff_one_part D hw hj e)
  subst j
  refine Finset.Subset.antisymm hj (fun x hx => ?_)
  have hc := C.part_subset i hx
  exact Finset.mem_sdiff.mpr ⟨hc, fun hd => hi ⟨x, Finset.mem_inter.mpr ⟨hc, hd⟩, hx⟩⟩

/-- If one class disappears on the common support, the other two survive
in full, yielding the complete directed cut of their original sizes. -/
theorem overlap_two_part_cut (C D : WeightedCopy A triangleArc w)
    (hD : D.OutsideIndependent) (hw : ∀ i, 0 < w i) {i : Fin 3}
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i) :
    ∃ p q : Fin 3, p ≠ i ∧ q ≠ i ∧ triangleArc p q ∧
      C.part p ∪ C.part q = C.carrier ∩ D.carrier ∧
      ∀ x ∈ C.part p, ∀ y ∈ C.part q, A x y := by
  obtain ⟨p, q, np, nq, e, last⟩ := triangleArc_remaining i
  have diff := C.difference_eq_missing_part D hD hw hi
  refine ⟨p, q, np, nq, e, ?_, fun _ hx _ hy => C.arc_of_triangle_parts hx hy e⟩
  classical
  ext x
  rw [Finset.mem_union, Finset.mem_inter]
  constructor
  · intro h
    obtain ⟨j, hj, hjx⟩ : ∃ j, j ≠ i ∧ x ∈ C.part j :=
      h.elim (fun h => ⟨p, np, h⟩) (fun h => ⟨q, nq, h⟩)
    have hc := C.part_subset j hjx
    refine ⟨hc, ?_⟩
    by_contra h
    exact hj (C.unique_part hjx (diff ▸ Finset.mem_sdiff.mpr ⟨hc, h⟩))
  · rintro ⟨hc, hd⟩
    obtain ⟨j, hj⟩ := C.mem_carrier.mp hc
    have ne : j ≠ i := fun e => hi ⟨x, Finset.mem_inter.mpr ⟨hc, hd⟩, e ▸ hj⟩
    rcases last j ne with rfl | rfl
    · exact Or.inl hj
    · exact Or.inr hj

theorem missing_parts_weight_eq (C D : WeightedCopy A triangleArc w)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent) (hw : ∀ i, 0 < w i)
    {i j : Fin 3} (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i)
    (hj : ¬ D.Survives (D.carrier ∩ C.carrier) j) : w i = w j := by
  have e := C.difference_card_eq D
  rw [C.difference_eq_missing_part D hD hw hi, D.difference_eq_missing_part C hC hw hj,
    C.size, D.size] at e
  exact e

end OrientedBlowup.WeightedCopy


namespace OrientedBlowup

theorem triangleRotate_preserves : ∀ d p q, triangleArc (triangleRotate d p) (triangleRotate d q)
    ↔ triangleArc p q := by decide +kernel

theorem triangleRotate_can_match : ∀ i j, ∃ d, triangleRotate d i = j := by decide +kernel

theorem triangleArc_cut_covers : ∀ i p q : Fin 3, p ≠ i → q ≠ i → triangleArc p q →
    ∀ k, k ≠ i → k = p ∨ k = q := by decide +kernel

theorem triangleArc_cut_unique : ∀ i p q p' q' : Fin 3,
    p ≠ i → q ≠ i → triangleArc p q →
    p' ≠ i → q' ≠ i → triangleArc p' q' → p = p' ∧ q = q' := by decide +kernel

namespace WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}

structure AlignedReplacement (C D : WeightedCopy A triangleArc w) where
  shift : Fin 3
  omitted : Fin 3
  lost : C.carrier \ D.carrier ⊆ C.part omitted
  gained : D.carrier \ C.carrier ⊆ D.part (triangleRotate shift omitted)
  kept : ∀ k, k ≠ omitted → C.part k = D.part (triangleRotate shift k)

theorem AlignedReplacement.directions {C D : WeightedCopy A triangleArc w}
    (P : AlignedReplacement C D) {i k : Fin 3} {b v x : V}
    (hb : b ∈ C.part i) (hbd : b ∉ D.carrier)
    (hvD : v ∈ D.carrier) (hvC : v ∉ C.carrier)
    (hx : x ∈ C.part k) (ne : k ≠ i) :
    (A v x ↔ triangleArc i k) ∧ (A x v ↔ triangleArc k i) := by
  have bi := C.unique_part hb (P.lost (Finset.mem_sdiff.mpr ⟨C.part_subset i hb, hbd⟩))
  subst i
  have hv := P.gained (Finset.mem_sdiff.mpr ⟨hvD, hvC⟩)
  have hxD := P.kept k ne ▸ hx
  have hk : triangleRotate P.shift k ≠ triangleRotate P.shift P.omitted :=
    fun e => ne (triangleRotate_injective P.shift e)
  exact ⟨(D.cross _ _ hk.symm v hv x hxD).trans (triangleRotate_preserves _ _ _),
    (D.cross _ _ hk x hxD v hv).trans (triangleRotate_preserves _ _ _)⟩

theorem aligned_of_aligned_intersections (C D : WeightedCopy A triangleArc w)
    {d i : Fin 3} (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gained : D.carrier \ C.carrier ⊆ D.part (triangleRotate d i))
    (align : ∀ k, C.part k ∩ D.carrier = D.part (triangleRotate d k) ∩ C.carrier) :
    Nonempty (AlignedReplacement C D) := by
  classical
  refine ⟨⟨d, i, lost, gained, fun k h => ?_⟩⟩
  have hC : C.part k ⊆ D.carrier := by
    intro x hx
    by_contra hn
    exact h (C.unique_part hx (lost (Finset.mem_sdiff.mpr ⟨C.part_subset k hx, hn⟩)))
  have hD : D.part (triangleRotate d k) ⊆ C.carrier := by
    intro x hx
    by_contra hn
    exact h (triangleRotate_injective d (D.unique_part hx
      (gained (Finset.mem_sdiff.mpr ⟨D.part_subset _ hx, hn⟩))))
  simpa only [Finset.inter_eq_left.mpr hC, Finset.inter_eq_left.mpr hD] using align k

/-- Entire loss is simultaneous, with the same number of vertices on each
side; the two surviving classes on each side form a full directed cut. -/
theorem whole_loss_both (C D : WeightedCopy A triangleArc w)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (hw : ∀ i, 0 < w i) {i : Fin 3}
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i) :
    ∃ j, ¬ D.Survives (D.carrier ∩ C.carrier) j ∧
      (C.carrier \ D.carrier = C.part i) ∧
      (D.carrier \ C.carrier = D.part j) ∧ w i = w j := by
  classical
  have notall : ¬∀ k, D.Survives (D.carrier ∩ C.carrier) k := by
    intro hall
    have hc := (C.overlap_survives_all_agrees D hC hD hw).mpr
      (by simpa only [Finset.inter_comm] using hall)
    exact hi (hc i)
  push Not at notall
  obtain ⟨j, hj⟩ := notall
  exact ⟨j, hj, C.difference_eq_missing_part D hD hw hi,
    D.difference_eq_missing_part C hC hw hj, C.missing_parts_weight_eq D hC hD hw hi hj⟩

theorem aligned_of_whole_loss_rotation (C D : WeightedCopy A triangleArc w)
    (hA : Oriented A) (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (hw : ∀ i, 0 < w i) {i j d : Fin 3}
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i)
    (hj : ¬ D.Survives (D.carrier ∩ C.carrier) j)
    (hd : triangleRotate d i = j) (inv : ∀ k, w k = w (triangleRotate d k)) :
    Nonempty (AlignedReplacement C D) := by
  obtain ⟨p, q, pi, qi, hpq, corp, cp⟩ := C.overlap_two_part_cut D hD hw hi
  obtain ⟨p', q', pj', qj', hpq', corp', cp'⟩ := D.overlap_two_part_cut C hC hw hj
  have pnj : triangleRotate d p ≠ j := fun e => pi (triangleRotate_injective d (e.trans hd.symm))
  have qnj : triangleRotate d q ≠ j := fun e => qi (triangleRotate_injective d (e.trans hd.symm))
  obtain ⟨mp, mq⟩ := triangleArc_cut_unique j (triangleRotate d p) (triangleRotate d q) p' q'
    pnj qnj ((triangleRotate_preserves d p q).mpr hpq) pj' qj' hpq'
  subst p'
  subst q'
  have cover : C.part p ∪ C.part q = D.part (triangleRotate d p) ∪ D.part (triangleRotate d q) :=
    corp.trans ((Finset.inter_comm ..).trans corp'.symm)
  obtain ⟨ep, eq⟩ := directed_cut_rigid hA cover cp cp'
    (by rw [C.size, D.size]; exact inv p)
  refine ⟨⟨d, i, (C.difference_eq_missing_part D hD hw hi).le,
    ?_, fun k ne => ?_⟩⟩
  · rw [hd, D.difference_eq_missing_part C hC hw hj]
  · rcases triangleArc_cut_covers i p q pi qi hpq k ne with rfl | rfl
    · exact ep
    · exact eq

theorem aligned_of_whole_loss_unique_weight (C D : WeightedCopy A triangleArc w)
    (hA : Oriented A) (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (hw : ∀ i, 0 < w i) {i : Fin 3}
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i)
    (unique : ∀ j, w j = w i → j = i) :
    Nonempty (AlignedReplacement C D) := by
  obtain ⟨j, hj, _, _, he⟩ := C.whole_loss_both D hC hD hw hi
  have e := unique j he.symm
  subst j
  exact C.aligned_of_whole_loss_rotation D hA hC hD hw hi hj (triangleRotate_zero i)
    (fun k => congrArg w (triangleRotate_zero k).symm)

theorem aligned_of_whole_loss_equal_weights (C D : WeightedCopy A triangleArc w)
    (hA : Oriented A) (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (hw : ∀ i, 0 < w i) {i : Fin 3} (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i)
    {s : ℕ} (same : ∀ k, w k = s) :
    Nonempty (AlignedReplacement C D) := by
  obtain ⟨j, hj, _, _, _⟩ := C.whole_loss_both D hC hD hw hi
  obtain ⟨d, hd⟩ := triangleRotate_can_match i j
  exact C.aligned_of_whole_loss_rotation D hA hC hD hw hi hj hd
    (fun k => (same k).trans (same _).symm)

theorem aligned_of_distinct_weights (C D : WeightedCopy A triangleArc w)
    (hA : Oriented A) (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (hw : ∀ i, 0 < w i) (hcard : 0 < (C.carrier \ D.carrier).card)
    (unique : Function.Injective w) : Nonempty (AlignedReplacement C D) := by
  classical
  by_cases hall : ∀ i, C.Survives (C.carrier ∩ D.carrier) i
  · obtain ⟨d, i, j, hl, hg, bal⟩ := C.overlap_rotation_weight_balance D hC hD hall
      ((C.overlap_survives_all_agrees D hC hD hw).mp hall)
    have hbal : TriangleWeightBalance w d i j (C.carrier \ D.carrier).card := fun k => (bal k).2
    obtain ⟨hd, hij⟩ := hbal.distinct_case unique hcard
    have he : triangleRotate d i = j := by simpa only [hd, triangleRotate_zero] using hij
    exact C.aligned_of_aligned_intersections D hl (he.symm ▸ hg) (fun k => (bal k).1)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact C.aligned_of_whole_loss_unique_weight D hA hC hD hw hi (fun j h => unique h)

theorem aligned_of_equal_weights (C D : WeightedCopy A triangleArc w)
    (hA : Oriented A) (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    (hw : ∀ i, 0 < w i) (hcard : 0 < (C.carrier \ D.carrier).card)
    {s : ℕ} (same : ∀ k, w k = s) : Nonempty (AlignedReplacement C D) := by
  classical
  by_cases hall : ∀ i, C.Survives (C.carrier ∩ D.carrier) i
  · obtain ⟨d, i, j, hl, hg, bal⟩ := C.overlap_rotation_weight_balance D hC hD hall
      ((C.overlap_survives_all_agrees D hC hD hw).mp hall)
    have hbal : TriangleWeightBalance w d i j (C.carrier \ D.carrier).card := fun k => (bal k).2
    have he := hbal.equal_case same hcard
    exact C.aligned_of_aligned_intersections D hl (he.symm ▸ hg) (fun k => (bal k).1)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact C.aligned_of_whole_loss_equal_weights D hA hC hD hw hi same

end WeightedCopy

end OrientedBlowup


