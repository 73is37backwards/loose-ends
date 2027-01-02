module
public import problems.melzak_right_cylinder.lean.Fiber
public import problems.melzak_right_cylinder.lean.SliceAverage
public import problems.melzak_right_cylinder.lean.TubeVolume
public import problems.melzak_right_cylinder.lean.Lower
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
noncomputable section
variable {n:ℕ}

/-- The fiber projection is the actual orthogonal projection image, including
the zero direction. Thus its compactness does not require a unit vector. -/
theorem projection_eq_orthogonalImage (K:Set (E n)) (u:E n) :
    projection K u=(Perp u).orthogonalProjectionOnto '' K := by
  ext y
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨(y:E n)+s • u,hs,?_⟩
    rw [map_add,map_smul,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hz : (Perp u).orthogonalProjectionOnto u=0 :=
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero u
    rw [hz,smul_zero,add_zero]
  · rintro ⟨x,hx,rfl⟩
    have hspan := (ℝ ∙ u).starProjection_apply_mem x
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hspan
    refine ⟨s,?_⟩
    change ((Perp u).orthogonalProjectionOnto x:E n)+s • u∈K
    rw [hs]
    change (ℝ ∙ u)ᗮ.starProjection x+(ℝ ∙ u).starProjection x∈K
    rw [Submodule.starProjection_orthogonal_val,sub_add_cancel]
    exact hx

theorem projection_mono_all {A B:Set (E n)} (hB:IsCompact B) (hAB:A⊆B) (u:E n) :
    projectionArea A u≤projectionArea B u := by
  unfold projectionArea
  rw [projection_eq_orthogonalImage,projection_eq_orthogonalImage]
  exact vol_mono_compact (hB.image (Perp u).orthogonalProjectionOnto.continuous) (image_mono hAB)

/-- All geometric and measure facts used in the lower proof are proved here
except the classical Kannan–Lovász–Simonovits isotropic inball theorem. -/
theorem lowerFacts_of_inball
    (hinball : ∀ K:Set (E n), Body K → CenteredSecondMoment K 1 →
      Metric.closedBall 0 1⊆K) : LowerFacts n := by
  constructor
  · intro K hK
    exact vol_pos hK
  · exact hinball
  · intro K u hK hu
    exact projection_pos hK hu
  · intro Q u t hQ hu ht
    exact segment_body hQ ht
  · intro Q u t hQ hu ht
    exact segment_vol hQ hu ht
  · intro Q K u hQ hK hsub
    exact projection_mono_all hQ.1 hsub u
  · intro A B hA hB hAB
    exact vol_mono_compact hB hAB
  · intro K c r hK
    exact homothety_compact hK c r
  · intro K r hK hr
    exact homothety_vol K 0 r hr
  · intro K u l hK hu hl
    exact erosion_vol hK hu hl
  · intro K u l hK hIso hu hl
    exact slab_erosion_mass hK hIso hu l
  · intro Q u a b hQ hu hab
    exact slice_average hQ hu hab
  · intro Q u s l hQ hu hl
    exact vol_tube_right_slice Q u s l hQ hu hl

end
end MelzakCylinder
