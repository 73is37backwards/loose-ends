module

public import problems.oriented_weighted_triangle_saturation.lean.weighted_foundation

/-! Rotating the types of a directed triangle does not change weighted
copy existence or oriented saturation. -/

@[expose] public section

namespace OrientedBlowup

variable {V : Type*} [DecidableEq V]
variable {A : V → V → Prop} {w w' : Fin 3 → ℕ}

noncomputable def triangleRotationEquiv (d : Fin 3) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective (triangleRotate d) ⟨triangleRotate_injective d,
    Finite.surjective_of_injective (triangleRotate_injective d)⟩

def WeightedCopy.reindexWeights (C : WeightedCopy A triangleArc w) (e : Fin 3 ≃ Fin 3)
    (he : ∀ i j, triangleArc (e i) (e j) ↔ triangleArc i j)
    (hw : ∀ i, w' i = w (e i)) : WeightedCopy A triangleArc w' where
  part i := C.part (e i)
  size i := (C.size (e i)).trans (hw i).symm
  disjoint i j ne := C.disjoint _ _ (fun h => ne (e.injective h))
  cross := by
    intro i j ne a ha b hb
    exact (C.cross (e i) (e j) (fun h => ne (e.injective h)) a ha b hb).trans (he i j)

theorem WeightedCopy.reindexWeights_carrier (C : WeightedCopy A triangleArc w)
    (e : Fin 3 ≃ Fin 3) (he : ∀ i j, triangleArc (e i) (e j) ↔ triangleArc i j)
    (hw : ∀ i, w' i = w (e i)) :
    (C.reindexWeights e he hw).carrier = C.carrier := by
  ext x
  rw [WeightedCopy.mem_carrier, WeightedCopy.mem_carrier]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,by simpa [WeightedCopy.reindexWeights] using hi⟩

theorem weighted_plus_reindex_weights (e : Fin 3 ≃ Fin 3)
    (he : ∀ i j, triangleArc (e i) (e j) ↔ triangleArc i j)
    (hw : ∀ i, w' i = w (e i)) :
    WeightedTrianglePlusCopy A w ↔ WeightedTrianglePlusCopy A w' := by
  constructor
  · rintro ⟨C,x,y,h,hnx,hny⟩
    exact ⟨C.reindexWeights e he hw,x,y,h,
      by rwa [WeightedCopy.reindexWeights_carrier],by rwa [WeightedCopy.reindexWeights_carrier]⟩
  · rintro ⟨C,x,y,h,hnx,hny⟩
    have hr (i j : Fin 3) : triangleArc (e.symm i) (e.symm j) ↔ triangleArc i j := by
      simpa using (he (e.symm i) (e.symm j)).symm
    have hv (i : Fin 3) : w i = w' (e.symm i) := by simpa using (hw (e.symm i)).symm
    exact ⟨C.reindexWeights e.symm hr hv,x,y,h,
      by rwa [WeightedCopy.reindexWeights_carrier],by rwa [WeightedCopy.reindexWeights_carrier]⟩

theorem weighted_literal_reindex_weights (e : Fin 3 ≃ Fin 3)
    (he : ∀ i j, triangleArc (e i) (e j) ↔ triangleArc i j)
    (hw : ∀ i, w' i = w (e i)) :
    WeightedTriangleLiteralSat A w ↔ WeightedTriangleLiteralSat A w' := by
  unfold WeightedTriangleLiteralSat
  simp_rw [weighted_plus_reindex_weights e he hw]

theorem weighted_literal_reindex_rotation {i j : Fin 3}
    {s u : ℕ} (hw : ∀ k, w k = if k = i then u else s)
    (hw' : ∀ k, w' k = if k = j then u else s) :
    WeightedTriangleLiteralSat A w ↔ WeightedTriangleLiteralSat A w' := by
  obtain ⟨d,h⟩ := triangleRotate_can_match j i
  let e := triangleRotationEquiv d
  have he : e j = i := h
  refine weighted_literal_reindex_weights e (triangleRotate_preserves d) ?_
  intro k
  rw [hw',hw]
  rw [← he]
  exact if_congr ⟨fun h => congrArg e h, fun h => e.injective h⟩ rfl rfl

end OrientedBlowup
