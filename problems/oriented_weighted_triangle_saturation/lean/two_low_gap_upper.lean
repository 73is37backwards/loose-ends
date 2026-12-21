module

public import problems.oriented_weighted_triangle_saturation.lean.two_low_transfers

@[expose] public section

namespace OrientedBlowup.WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}
variable {s u : ℕ} {hi : Fin 3}

/-- Avoiding a high vertex can only be a nontrivial partial card. Its new
high label aligns with one of the old low classes. --/
theorem two_low_high_card (C E : WeightedCopy A triangleArc w) (hA : Oriented A)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = hi then s else u)
    {b : V} (hb : b ∈ C.part hi) (hbE : b ∉ E.carrier) :
    (C.carrier \ E.carrier).card = s-u ∧ ∃ d : Fin 3, d ≠ 0 ∧
      (C.carrier \ E.carrier ⊆ C.part hi) ∧ (E.carrier \ C.carrier ⊆ E.part hi) ∧
      ∀ k, C.part k ∩ E.carrier = E.part (triangleRotate d k) ∩ C.carrier := by
  classical
  have lost : b ∈ C.carrier \ E.carrier := Finset.mem_sdiff.mpr ⟨C.part_subset hi hb,hbE⟩
  have ht : 0 < (C.carrier \ E.carrier).card := Finset.card_pos.mpr ⟨b,lost⟩
  have entrants : (E.carrier \ C.carrier).Nonempty :=
    Finset.card_pos.mp (by rw [← C.difference_card_eq E]; exact ht)
  have unique (j : Fin 3) (ej : w j = w hi) : j = hi := by
    by_contra hn
    have hl := two_low_weight_low hw hn
    have hhigh := two_low_weight_high hw
    omega
  have allC : ∀ k, C.Survives (C.carrier ∩ E.carrier) k := by
    intro k
    by_contra hn
    have er := C.difference_eq_missing_part E (rules.outside E) hpos hn
    have eq := C.unique_part hb (er ▸ lost)
    subst k
    obtain ⟨P⟩ := C.aligned_of_whole_loss_unique_weight E hA
      (rules.outside C) (rules.outside E) hpos hn unique
    exact C.two_low_no_aligned_omission E rules hpos u_lt_s hw P entrants
  have allE := (C.overlap_survives_all_agrees E (rules.outside C) (rules.outside E) hpos).mp allC
  obtain ⟨d,a,c,hl,hg,bal⟩ := C.overlap_rotation_weight_balance E
    (rules.outside C) (rules.outside E) allC allE
  have e := C.unique_part hb (hl lost)
  subst a
  have hbal : TriangleWeightBalance w d hi c (C.carrier \ E.carrier).card := fun m => (bal m).2
  have hd : d ≠ 0 := by
    intro e
    have c_eq := hbal.same_replacement_class_of_rotation_zero e ht
    have hrot : triangleRotate d hi = c := by simpa only [e,triangleRotate_zero] using c_eq
    obtain ⟨P⟩ := C.aligned_of_aligned_intersections E hl (hrot.symm ▸ hg) (fun m => (bal m).1)
    exact C.two_low_no_aligned_omission E rules hpos u_lt_s hw P entrants
  obtain ⟨_,_,ec,hs⟩ := hbal.two_low_case u_lt_s hw hd
  exact ⟨hs,d,hd,hl,ec ▸ hg,fun m => (bal m).1⟩

/-- All entrants of a partial card avoiding an old high vertex lie in any
fixed whole card avoiding the other small class. This bounds s-u by u. -/
theorem two_low_gap_le_small (C : WeightedCopy A triangleArc w)
    (hA : Oriented A) (rules : WeightedTriangleCoreRules A w) (hpos : ∀ k, 0 < w k)
    (u_lt_s : u < s) (hw : ∀ k, w k = if k = hi then s else u) :
    s-u ≤ u := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos hi : 0 < (C.part hi).card)
  obtain ⟨D,hbD⟩ := rules.avoid b
  obtain ⟨ht,d,hd,_,gained,align⟩ := C.two_low_high_card D hA rules hpos u_lt_s hw hb hbD
  obtain ⟨k,kr⟩ := triangleRotate_surjective d hi
  have khi : k ≠ hi := fun e => triangleRotate_nonzero_ne_self d hi hd (e ▸ kr)
  obtain ⟨j,jk,jhi⟩ := triangleArc_third_index k hi khi
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos j : 0 < (C.part j).card)
  have hxD := C.kept_other_parts D (rules.outside D) triangleArc_complete jhi.symm hb hbD hx
  have hxd : x ∈ D.part (triangleRotate d j) :=
    (Finset.mem_inter.mp (align j ▸ Finset.mem_inter.mpr ⟨hx,hxD⟩)).1
  obtain ⟨E,hxE⟩ := rules.avoid x
  have subset : D.carrier \ C.carrier ⊆ E.carrier \ C.carrier := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨?_,(Finset.mem_sdiff.mp hv).2⟩
    by_contra hn
    have ne : triangleRotate d j ≠ hi :=
      fun e => jk (triangleRotate_injective d (e.trans kr.symm))
    have hne : hi ≠ triangleRotate d j := ne.symm
    have ha := gained hv
    have e : Adj A v x := by
      rcases triangleArc_complete hi (triangleRotate d j) hne with f | f
      · exact Or.inl (D.arc_of_triangle_parts ha hxd f)
      · exact Or.inr (D.arc_of_triangle_parts hxd ha f)
    exact rules.outside E v hn x hxE e
  have hsize := Finset.card_le_card subset
  rw [← C.difference_card_eq D, ht, ← C.difference_card_eq E,
    C.two_low_small_card_whole E rules hpos u_lt_s hw jhi hx hxE,
    C.size, two_low_weight_low hw jhi] at hsize
  exact hsize

end OrientedBlowup.WeightedCopy


