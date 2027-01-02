module
public import problems.melzak_right_cylinder.lean.Covariance
public import problems.melzak_right_cylinder.lean.Diagonal
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators Pointwise
noncomputable section

variable {n : ℕ}

/-- The pullback of a unit functional through the scaling by square roots of
covariance eigenvalues has variance one. All quantities are actual integrals. -/
theorem covariance_normalized_direction {M : Set (E n)} (hM : Body M)
    (C : E n →ₗ[ℝ] E n) (hC : C = covariance M)
    (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ) (ha : ∀ i,0<a i)
    (heig : ∀ (v : E n) (i : Fin n), b.repr (C v) i=(a i)^2*b.repr v i)
    (u : E n) (hu : ‖u‖=1) :
    ∫ x in M, (inner ℝ u ((inverseScale b a (fun i => (ha i).ne')).symm x))^2 = vol M := by
  let v := pullDirection b a (fun i => (ha i).ne') u
  have hinner (x : E n) : inner ℝ u ((inverseScale b a (fun i => (ha i).ne')).symm x) = inner ℝ v x :=
    pullDirection_inner b a _ u x
  simp_rw [hinner]
  have hvC : inner ℝ (C v) v = inner ℝ u u := by
    rw [← b.repr.inner_map_map (C v) v]
    simp only [PiLp.inner_apply,Real.inner_apply,heig]
    simp_rw [show ∀ i, b.repr v i = u i/a i from pullDirection_repr b a _ u]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(ha i).ne']
  have hvC' : inner ℝ (C v) v = 1 := by rw [hvC,real_inner_self_eq_norm_sq,hu,one_pow]
  have hc := covariance_inner hM.1 v v
  rw [← hC,hvC'] at hc
  simp_rw [← pow_two] at hc
  have hV : 0<vol M := vol_pos hM
  field_simp [hV.ne'] at hc
  linarith

/-- Every compact convex body with nonempty interior has an actual centered,
unit-covariance normalization, with orthogonal columns in the inverse map.
This constructs the normalization from the spectral theorem in Mathlib. -/
theorem exists_normalizedBody {K : Set (E n)} (hK : Body K) : Nonempty (NormalizedBody K) := by
  let M := centered K
  have hM : Body M := centered_body hK
  let C := covariance M
  have hC : C.IsSymmetric := covariance_symmetric hM.1
  have hn : Module.finrank ℝ (E n) = n := by simp
  let b := hC.eigenvectorBasis hn
  let eig : Fin n → ℝ := hC.eigenvalues hn
  have heig (i : Fin n) : 0<eig i := by
    have hb : b i ≠ 0 := by
      intro h
      have hh := b.norm_eq_one i
      simp [h] at hh
    have hp := covariance_positive hM hb
    change 0 < inner ℝ (C (b i)) (b i) at hp
    have he : C (b i) = eig i • b i := hC.apply_eigenvectorBasis hn i
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one] at hp
    exact hp
  let a : Fin n→ℝ := fun i => Real.sqrt (eig i)
  have ha (i : Fin n) : 0<a i := Real.sqrt_pos.mpr (heig i)
  have hsq (i : Fin n) : (a i)^2=eig i := Real.sq_sqrt (heig i).le
  let T := inverseScale b a (fun i => (ha i).ne')
  let L := affineImage M T.symm 0
  have hL : Body L := affine_body hM T.symm 0
  have heig (v : E n) (i : Fin n) : b.repr (C v) i=(a i)^2*b.repr v i := by
    rw [hsq]
    exact hC.eigenvectorBasis_apply_self_apply hn v i
  have hIso : CenteredSecondMoment L 1 := by
    intro u hu
    let v := pullDirection b a (fun i => (ha i).ne') u
    have hv (x : E n) : inner ℝ u (T.symm x) = inner ℝ v x := pullDirection_inner b a _ u x
    constructor
    · change ∫ x in affineImage M T.symm 0, inner ℝ u x = 0
      rw [affine_integral hM.1]
      simp_rw [zero_add,hv,show ∫ x in M, inner ℝ v x = 0 from centered_first hK v,mul_zero]
    · change (∫ x in affineImage M T.symm 0, (inner ℝ u x)^2) = 1*vol (affineImage M T.symm 0)
      rw [affine_integral hM.1,affine_vol,one_mul]
      simp only [zero_add]
      exact congrArg (|LinearMap.det (T.symm : E n →ₗ[ℝ] E n)| * ·)
        (covariance_normalized_direction hM C rfl b a ha heig u hu)
  have hKimage : K = affineImage L T (centroid K) := by
    ext x; constructor
    · intro hx
      let y := -centroid K+x
      have hy : y∈M := ⟨x,hx,rfl⟩
      refine ⟨T.symm y, ⟨y,hy,zero_add _⟩,?_⟩
      change centroid K+T (T.symm y)=x
      simp [y]
    · rintro ⟨z,⟨y,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
      simp only [zero_add,LinearEquiv.apply_symm_apply,LinearEquiv.refl_apply]
      simpa [add_assoc] using hw
  exact ⟨⟨L,hL,hIso,T,centroid K,hKimage,inverseScale_columns b a ha⟩⟩

/-- A lower volume bound for a coordinate cylinder is preserved by undoing
the normalization, with no change in its relative size. -/
theorem transfer_normalized_lower {K : Set (E n)} (N : NormalizedBody K)
    (i : Fin n) (B : Set (E n)) {l s R : ℝ} (hl : 0<l) (hBc : IsCompact B)
    (hBv : Convex ℝ B) (hplane : ∀ b∈B, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) b=s)
    (hsub : tube B (EuclideanSpace.basisFun (Fin n) ℝ i) l ⊆ N.L)
    (hvol : vol N.L/R ≤ vol (tube B (EuclideanSpace.basisFun (Fin n) ℝ i) l)) :
    ∃ Z : Set (E n), RightCylinder Z ∧ Z ⊆ K ∧ vol K/R ≤ vol Z := by
  let X := tube B (EuclideanSpace.basisFun (Fin n) ℝ i) l
  let Z := affineImage X N.T N.c
  refine ⟨Z, affine_coordinate_cylinder N i B hl hBc hBv hplane, affine_subset N hsub,?_⟩
  have hKvol : vol K = |LinearMap.det (N.T : E n →ₗ[ℝ] E n)| * vol N.L :=
    (congrArg vol N.image_eq).trans (affine_vol N.L N.T N.c)
  rw [hKvol,show vol Z=|LinearMap.det (N.T : E n →ₗ[ℝ] E n)| * vol X from affine_vol X N.T N.c]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hvol (abs_nonneg _)

end
end MelzakCylinder
