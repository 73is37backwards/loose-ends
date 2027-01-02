module
public import problems.melzak_right_cylinder.lean.Defs
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise
noncomputable section

/-- An isotropic body together with an inverse affine normalization whose
linear columns are orthogonal. Such an inverse preserves coordinate-axis
right cylinders. -/
structure NormalizedBody {n : ℕ} (K : Set (E n)) where
  L : Set (E n)
  body : Body L
  moment : CenteredSecondMoment L 1
  T : E n ≃ₗ[ℝ] E n
  c : E n
  image_eq : K = affineImage L T c
  orthogonalColumns : ∀ (i : Fin n) (x : E n),
    inner ℝ (T (EuclideanSpace.basisFun (Fin n) ℝ i)) (T x) =
      ‖T (EuclideanSpace.basisFun (Fin n) ℝ i)‖^2 *
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) x

/-- The actual tube is transported, not merely its volume. -/
theorem affine_tube_eq {n : ℕ} (B : Set (E n)) (T : E n ≃ₗ[ℝ] E n) (c u w : E n)
    {a : ℝ} (ha : 0 < a) (huw : T u = a • w) (l : ℝ) :
    affineImage (tube B u l) T c = tube (affineImage B T c) w (a*l) := by
  ext x
  constructor
  · rintro ⟨y,⟨b,hb,t,ht,rfl⟩,rfl⟩
    refine ⟨c+T b, ⟨b,hb,rfl⟩, a*t, ⟨mul_nonneg ha.le ht.1, mul_le_mul_of_nonneg_left ht.2 ha.le⟩,?_⟩
    change c + T (b+t • u) = c+T b+(a*t) • w
    rw [map_add,map_smul,huw,smul_smul,mul_comm t a,add_assoc]
  · rintro ⟨y,⟨b,hb,rfl⟩,t,ht,rfl⟩
    have ht' : t/a ∈ Icc 0 l := ⟨div_nonneg ht.1 ha.le,(div_le_iff₀ ha).mpr (by simpa [mul_comm] using ht.2)⟩
    refine ⟨b+(t/a) • u,⟨b,hb,t/a,ht',rfl⟩,?_⟩
    change c+T (b+(t/a) • u)=c+T b+t • w
    rw [map_add,map_smul,huw,smul_smul,div_mul_cancel₀ _ ha.ne',add_assoc]

/-- An affine map whose column in the selected normal direction is orthogonal
to the other columns sends an actual coordinate right cylinder to a right cylinder. -/
theorem affine_coordinate_cylinder {n : ℕ} {K : Set (E n)} (N : NormalizedBody K)
    (i : Fin n) (B : Set (E n)) {l s : ℝ} (hl : 0<l) (hBc : IsCompact B)
    (hBv : Convex ℝ B) (hplane : ∀ b∈B, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) b=s) :
    RightCylinder (affineImage (tube B (EuclideanSpace.basisFun (Fin n) ℝ i) l) N.T N.c) := by
  let u := EuclideanSpace.basisFun (Fin n) ℝ i
  let a := ‖N.T u‖
  have hu : ‖u‖=1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
  have htu : N.T u ≠ 0 := by
    intro h
    have hu0 : u=0 := N.T.injective (by simpa using h)
    simp [hu0] at hu
  have ha : 0<a := norm_pos_iff.mpr htu
  let w := a⁻¹ • N.T u
  have hw : ‖w‖=1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  have huw : N.T u = a • w := by
    dsimp [w]
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  let B' := affineImage B N.T N.c
  refine ⟨B',w,a*l,inner ℝ w N.c+a*s,hw,mul_pos ha hl,?_,?_,?_,?_⟩
  · exact hBc.image (continuous_const.add N.T.toContinuousLinearEquiv.continuous)
  · exact hBv.affine_image ((AffineMap.const ℝ (E n) N.c) + N.T.toLinearMap.toAffineMap)
  · rintro b ⟨x,hx,rfl⟩
    change inner ℝ w (N.c+N.T x)=inner ℝ w N.c+a*s
    rw [inner_add_right]
    congr 1
    have h := N.orthogonalColumns i x
    change inner ℝ (N.T u) (N.T x)=a^2*inner ℝ u x at h
    rw [show w=a⁻¹ • N.T u by rfl,real_inner_smul_left,h,hplane x hx]
    field_simp [ha.ne']
  · exact affine_tube_eq B N.T N.c u w ha huw l

/-- Containment under the inverse normalization. -/
theorem affine_subset {n : ℕ} {K : Set (E n)} (N : NormalizedBody K)
    {A : Set (E n)} (hA : A ⊆ N.L) : affineImage A N.T N.c ⊆ K := by
  exact (Set.image_mono hA).trans (Eq.subset N.image_eq.symm)

end
end MelzakCylinder
