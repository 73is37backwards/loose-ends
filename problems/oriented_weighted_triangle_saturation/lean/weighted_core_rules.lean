module

public import problems.oriented_weighted_triangle_saturation.lean.aligned_replacement

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V] {A : V → V → Prop} {w : Fin 3 → ℕ}

structure WeightedTriangleCoreRules (A : V → V → Prop) (w : Fin 3 → ℕ) : Prop where
  outside : ∀ C : WeightedCopy A triangleArc w, C.OutsideIndependent
  avoid : ∀ x : V, ∃ C : WeightedCopy A triangleArc w, x ∉ C.carrier
  active : ∀ x : V, ∃ y, Adj A x y

theorem triangleArc_separates_pair : ∀ i j : Fin 3, i ≠ j → ∃ k,
    k ≠ i ∧ k ≠ j ∧ ¬ (triangleArc i k ↔ triangleArc j k) := by decide +kernel

/-- Aligned replacements in every avoiding card are incompatible with an
old arc incident to a vertex outside the starting copy. -/
theorem weighted_no_core_of_aligned (C : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hw : ∀ i, 0 < w i)
    (align : ∀ C D : WeightedCopy A triangleArc w, 0 < (C.carrier \ D.carrier).card →
      Nonempty (WeightedCopy.AlignedReplacement C D)) : False := by
  classical
  have some_part (j : Fin 3) : ∃ x ∈ C.part j, True := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
    exact ⟨x, hx, trivial⟩
  have positive (D : WeightedCopy A triangleArc w) {b : V}
      (hb : b ∈ C.carrier) (hd : b ∉ D.carrier) : 0 < (C.carrier \ D.carrier).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hd⟩⟩
  have included (D : WeightedCopy A triangleArc w) {b v : V}
      (hb : b ∉ D.carrier) (e : Adj A v b) : v ∈ D.carrier := by
    by_contra hn
    exact rules.outside D v hn b hb e
  obtain ⟨a, ha, _⟩ := some_part 0
  obtain ⟨D₀, haD⟩ := rules.avoid a
  have ht := positive D₀ (C.part_subset 0 ha) haD
  rw [C.difference_card_eq D₀] at ht
  obtain ⟨v, hv⟩ := Finset.card_pos.mp ht
  have hvC := (Finset.mem_sdiff.mp hv).2
  obtain ⟨b, e⟩ := rules.active v
  have hbC := included C hvC (show Adj A b v from e.symm)
  obtain ⟨i, hb⟩ := C.mem_carrier.mp hbC
  obtain ⟨D, hbD⟩ := rules.avoid b
  have hvD := included D hbD e
  obtain ⟨P⟩ := align C D (positive D hbC hbD)
  obtain ⟨j, ji⟩ := exists_ne i
  obtain ⟨c, hc, _⟩ := some_part j
  obtain ⟨dir₁, dir₂⟩ := P.directions hb hbD hvD hvC hc ji
  have vc : Adj A v c := by
    rcases triangleArc_complete i j ji.symm with f | f
    · exact Or.inl (dir₁.mpr f)
    · exact Or.inr (dir₂.mpr f)
  obtain ⟨E, hcE⟩ := rules.avoid c
  have hvE := included E hcE vc
  obtain ⟨R⟩ := align C E (positive E (C.part_subset j hc) hcE)
  obtain ⟨k, ki, kj, kn⟩ := triangleArc_separates_pair i j ji.symm
  obtain ⟨x, hx, _⟩ := some_part k
  exact kn ((P.directions hb hbD hvD hvC hx ki).1.symm.trans (R.directions hc hcE hvE hvC hx kj).1)

theorem weighted_no_core_distinct (hA : Oriented A) (C : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hw : ∀ i, 0 < w i)
    (h : Function.Injective w) : False :=
  weighted_no_core_of_aligned C rules hw (fun C' D ht =>
    C'.aligned_of_distinct_weights D hA (rules.outside C') (rules.outside D) hw ht h)

theorem weighted_no_core_equal (hA : Oriented A) (C : WeightedCopy A triangleArc w)
    (rules : WeightedTriangleCoreRules A w) (hw : ∀ i, 0 < w i)
    {s : ℕ} (h : ∀ i, w i = s) : False :=
  weighted_no_core_of_aligned C rules hw (fun C' D ht =>
    C'.aligned_of_equal_weights D hA (rules.outside C') (rules.outside D) hw ht h)

end OrientedBlowup


