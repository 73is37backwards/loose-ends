module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_linear_upper

@[expose] public section

namespace OrientedBlowup

theorem triangleArc_third_index : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide +kernel

theorem triangleArc_opposite_towards_third : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
    ¬ (triangleArc i k ↔ triangleArc j k) := by decide +kernel

namespace WeightedCopy

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}

theorem AlignedReplacement.directions_of_member {C D : WeightedCopy A triangleArc w}
    (P : AlignedReplacement C D) {k : Fin 3} {v x : V}
    (hvD : v ∈ D.carrier) (hvC : v ∉ C.carrier)
    (hx : x ∈ C.part k) (ne : k ≠ P.omitted) :
    (A v x ↔ triangleArc P.omitted k) ∧ (A x v ↔ triangleArc k P.omitted) := by
  have hv := P.gained (Finset.mem_sdiff.mpr ⟨hvD, hvC⟩)
  have hxD := P.kept k ne ▸ hx
  have hk : triangleRotate P.shift k ≠ triangleRotate P.shift P.omitted :=
    fun e => ne (triangleRotate_injective P.shift e)
  exact ⟨(D.cross _ _ hk.symm v hv x hxD).trans (triangleRotate_preserves _ _ _),
    (D.cross _ _ hk x hxD v hv).trans (triangleRotate_preserves _ _ _)⟩

/-- With two heavier classes and residue smaller than their size, an avoiding
card cannot replace a nonzero number of vertices of a heavier old class
with vertices having that same aligned type. -/
theorem two_high_no_aligned_high_omission (C D : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hpos : ∀ i, 0 < w i)
    {s u : ℕ} (u_lt_s : u < s) {lo : Fin 3}
    (hw : ∀ k, w k = if k = lo then u else s)
    (small : ∀ E : WeightedCopy A triangleArc w, (C.carrier \ E.carrier).card < s)
    (P : AlignedReplacement C D) (hhigh : P.omitted ≠ lo)
    (nonzero : (D.carrier \ C.carrier).Nonempty) : False := by
  classical
  let i := P.omitted
  obtain ⟨k, ki, klo⟩ := triangleArc_third_index i lo hhigh
  obtain ⟨v, hv⟩ := nonzero
  obtain ⟨hvD,hvC⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [C.size]; exact hpos k : 0 < (C.part k).card)
  obtain ⟨vb, bv⟩ := P.directions_of_member hvD hvC hb ki
  have hAdj : Adj A v b := by
    rcases triangleArc_complete i k ki.symm with o | o
    · exact Or.inl (vb.mpr o)
    · exact Or.inr (bv.mpr o)
  obtain ⟨E, hbE⟩ := rules.avoid b
  have hvE : v ∈ E.carrier := by
    by_contra hn
    exact rules.outside E v hn b hbE hAdj
  let t := (C.carrier \ E.carrier).card
  have ht : 0 < t := Finset.card_pos.mpr
    ⟨b, Finset.mem_sdiff.mpr ⟨C.part_subset k hb,hbE⟩⟩
  have wk : w k = s := by rw [hw k]; simp [klo]
  have wlo : w lo = u := by rw [hw lo]; simp
  have allC (m : Fin 3) : C.Survives (C.carrier ∩ E.carrier) m := by
    by_contra no
    have eq := C.difference_eq_missing_part E (rules.outside E) hpos no
    have b' : b ∈ C.part m := eq ▸ Finset.mem_sdiff.mpr ⟨C.part_subset k hb,hbE⟩
    have he := C.unique_part hb b'
    have hsmall := small E
    rw [eq, C.size, ← he, wk] at hsmall
    omega
  have allE := (C.overlap_survives_all_agrees E (rules.outside C) (rules.outside E) hpos).mp allC
  obtain ⟨d, a, j, lost, gained, bal⟩ := C.overlap_rotation_weight_balance E
    (rules.outside C) (rules.outside E) allC allE
  have e : k = a := C.unique_part hb (lost (Finset.mem_sdiff.mpr ⟨C.part_subset k hb, hbE⟩))
  subst a
  have bal' : TriangleWeightBalance w d k j t := fun m => (bal m).2
  by_cases hd : d = 0
  · have eq := bal'.same_replacement_class_of_rotation_zero hd ht
    have he : triangleRotate d k = j := by simpa only [hd, triangleRotate_zero] using eq
    obtain ⟨R⟩ := C.aligned_of_aligned_intersections E lost (he.symm ▸ gained) (fun m => (bal m).1)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp
      (by rw [C.size]; exact hpos lo : 0 < (C.part lo).card)
    have ea := (P.directions_of_member hvD hvC hx hhigh.symm).1
    have eb := (R.directions hb hbE hvE hvC hx klo.symm).1
    exact triangleArc_opposite_towards_third i k lo ki.symm hhigh.symm klo.symm (ea.symm.trans eb)
  · have vals m : w m = u ∨ w m = s := by
      rw [hw m]
      split_ifs <;> simp
    obtain ⟨_, _, _, _, l, lj, lw⟩ := bal'.two_values_nonzero vals u_lt_s hd wk wlo
    obtain ⟨_, rk, jlo, _⟩ := bal'.two_high_case u_lt_s hw hd
    have ll : l = lo := by
      by_contra e
      rw [hw l] at lw
      simp only [e, ite_false] at lw
      omega
    subst l
    obtain ⟨x, hx, hxk⟩ := allC k
    have hxE := (Finset.mem_inter.mp hx).2
    have xE : x ∈ E.part (triangleRotate d k) :=
      (Finset.mem_inter.mp ((bal k).1 ▸ Finset.mem_inter.mpr ⟨hxk,hxE⟩)).1
    have vE : v ∈ E.part j := gained (Finset.mem_sdiff.mpr ⟨hvE, hvC⟩)
    have ne : j ≠ triangleRotate d k := fun e => jlo (e.trans rk)
    have ea := (P.directions_of_member hvD hvC hxk ki).1
    have eb : A v x ↔ triangleArc lo k :=
      (E.cross j _ ne v vE x xE).trans (lj ▸ triangleRotate_preserves d lo k)
    exact triangleArc_opposite_towards_third i lo k hhigh ki klo (ea.symm.trans eb)

end WeightedCopy

end OrientedBlowup


