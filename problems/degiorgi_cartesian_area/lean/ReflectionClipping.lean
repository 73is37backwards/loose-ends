module

public import problems.degiorgi_cartesian_area.lean.AreaSupportBasic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace DeGiorgiCartesian

open Set Finset
open scoped Matrix BigOperators InnerProductSpace
noncomputable section

/-- Householder reflection of a unit coordinate vector. -/
def unitReflect {m : ℕ} (e : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec e e

lemma unitReflect_transpose {m : ℕ} (e : Fin m → ℝ) :
    (unitReflect e)ᵀ = unitReflect e := by
  simp [unitReflect, Matrix.transpose_vecMulVec]

lemma unitOuter_idempotent {m : ℕ} (e : Fin m → ℝ) (he : e ⬝ᵥ e = 1) :
    Matrix.vecMulVec e e * Matrix.vecMulVec e e = Matrix.vecMulVec e e := by
  rw [Matrix.vecMulVec_mul_vecMulVec,he,one_smul]

lemma unitReflect_sq {m : ℕ} (e : Fin m → ℝ) (he : e ⬝ᵥ e = 1) :
    unitReflect e * unitReflect e = 1 := by
  let Q := Matrix.vecMulVec e e
  have hQ : Q*Q=Q := unitOuter_idempotent e he
  change (1-(2:ℝ)•Q)*(1-(2:ℝ)•Q) = 1
  simp only [sub_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hQ]
  module

lemma unitReflect_orth {m : ℕ} (e : Fin m → ℝ) (he : e ⬝ᵥ e = 1) :
    (unitReflect e)ᵀ * unitReflect e = 1 ∧ unitReflect e * (unitReflect e)ᵀ = 1 := by
  rw [unitReflect_transpose,unitReflect_sq e he]
  exact ⟨rfl,rfl⟩

@[simp] lemma areaMatrix_smul_reflect {n k : ℕ} (t : ℝ) (A : AreaMat n k) :
    areaMatrix (t • A) = t • areaMatrix A := by ext i j; rfl

@[simp] lemma areaMatrix_add_reflect {n k : ℕ} (A B : AreaMat n k) :
    areaMatrix (A+B) = areaMatrix A + areaMatrix B := by ext i j; rfl

@[simp] lemma areaMatrix_neg_reflect {n k : ℕ} (A : AreaMat n k) :
    areaMatrix (-A) = -areaMatrix A := by ext i j; rfl

@[simp] lemma areaMatrix_zero_reflect {n k : ℕ} :
    areaMatrix (0 : AreaMat n k) = 0 := by ext i j; rfl

/-- Bi-orthogonal invariance includes simultaneous sign reversal. -/
theorem even_density {n k : ℕ} {F : AreaMat n k → ℝ} (hInv : AreaInvariant F)
    (A : AreaMat n k) : F (-A) = F A := by
  have h := hInv A (-1) 1 (by simp) (by simp)
  have he : areaFromMatrix (-areaMatrix A) = -A := by
    rw [← areaMatrix_neg_reflect,areaFromMatrix_matrix]
  simpa [he] using h

/-- Every convex even density has its minimum at zero. -/
theorem zero_minimum_density {n k : ℕ} {F : AreaMat n k → ℝ}
    (hInv : AreaInvariant F) (hConv : ConvexOn ℝ univ F) (A : AreaMat n k) :
    F 0 ≤ F A := by
  have h := hConv.2 (mem_univ A) (mem_univ (-A)) (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
  have he : (1/2:ℝ) • A + (1/2:ℝ) • (-A) = 0 := by module
  rw [he,even_density hInv A] at h
  simp only [smul_eq_mul] at h
  linarith

/-- Projection on the orthogonal complement of e is the midpoint of the
identity and its Householder reflection, in the actual Frobenius carrier. -/
lemma radial_projection_midpoint {n k : ℕ} (A : AreaMat n k) (e : Fin k → ℝ) :
    (1/2:ℝ) • A + (1/2:ℝ) • areaFromMatrix (unitReflect e * areaMatrix A) =
      areaFromMatrix ((1-Matrix.vecMulVec e e)*areaMatrix A) := by
  apply_fun areaMatrix
  · simp only [areaMatrix_add_reflect,areaMatrix_smul_reflect,areaMatrix_fromMatrix,unitReflect,
      Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,smul_sub,smul_smul]
    module
  · intro x y he
    simpa using congrArg areaFromMatrix he

/-- Radial projection derivative is a nonnegative scaling of an orthogonal
projection. Convexity and left-orthogonal invariance lower the density.
This avoids any SVD in the clipping argument. -/
theorem radial_clip_density {n k : ℕ} {F : AreaMat n k → ℝ}
    (hInv : AreaInvariant F) (hConv : ConvexOn ℝ univ F)
    (A : AreaMat n k) (e : Fin k → ℝ) (he : e ⬝ᵥ e = 1)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    F (θ • areaFromMatrix ((1-Matrix.vecMulVec e e)*areaMatrix A)) ≤ F A := by
  let C := areaFromMatrix ((1-Matrix.vecMulVec e e)*areaMatrix A)
  let R := areaFromMatrix (unitReflect e * areaMatrix A)
  have hR : F R = F A := by
    simpa [R] using hInv A (unitReflect e) 1 (unitReflect_orth e he).1 (by simp)
  have hC : F C ≤ F A := by
    have h := hConv.2 (mem_univ A) (mem_univ R) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
    change F ((1/2:ℝ) • A+(1/2:ℝ) • areaFromMatrix (unitReflect e * areaMatrix A)) ≤ _ at h
    rw [radial_projection_midpoint,hR] at h
    change F C ≤ _ at h
    simp only [smul_eq_mul] at h
    linarith
  have h := hConv.2 (mem_univ C) (mem_univ (0 : AreaMat n k)) hθ
    (sub_nonneg.mpr hθ') (show θ+(1-θ)=1 by ring)
  rw [smul_zero,add_zero] at h
  have h0 := zero_minimum_density hInv hConv A
  exact h.trans (by
    calc
      θ • F C + (1-θ) • F 0 ≤ θ * F A + (1-θ) * F A :=
        add_le_add (mul_le_mul_of_nonneg_left hC hθ)
          (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hθ'))
      _ = F A := by ring)

/-- A matrix annihilating the normal is fixed by its right reflection. -/
lemma right_reflect_fixes {n k : ℕ} (A : AreaMat n k) (ν : Fin n → ℝ)
    (hN : areaMatrix A *ᵥ ν = 0) :
    areaMatrix A * unitReflect ν = areaMatrix A := by
  rw [unitReflect,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_vecMulVec,hN]
  simp

/-- A rank-one matrix with normal column flips sign under the reflection. -/
lemma outer_reflect_neg {n k : ℕ} (v : Fin k → ℝ) (ν : Fin n → ℝ)
    (hν : ν ⬝ᵥ ν = 1) :
    Matrix.vecMulVec v ν * unitReflect ν = -(Matrix.vecMulVec v ν) := by
  rw [unitReflect,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.vecMulVec_mul_vecMulVec,hν,one_smul]
  module

/-- Reflection makes the density even on each normal rank-one direction. -/
lemma even_normal_line {n k : ℕ} {F : AreaMat n k → ℝ} (hInv : AreaInvariant F)
    (A : AreaMat n k) (ν : Fin n → ℝ) (hν : ν ⬝ᵥ ν = 1)
    (hN : areaMatrix A *ᵥ ν = 0) (v : Fin k → ℝ) (t : ℝ) :
    F (A+t • areaFromMatrix (Matrix.vecMulVec v ν)) =
      F (A+(-t) • areaFromMatrix (Matrix.vecMulVec v ν)) := by
  have h := hInv (A+t • areaFromMatrix (Matrix.vecMulVec v ν)) 1 (unitReflect ν)
    (by simp) (unitReflect_orth ν hν).2
  have he : areaFromMatrix ((1 : Matrix (Fin k) (Fin k) ℝ)*areaMatrix (A+t • areaFromMatrix (Matrix.vecMulVec v ν))*unitReflect ν) =
      A+(-t) • areaFromMatrix (Matrix.vecMulVec v ν) := by
    apply_fun areaMatrix
    · simp [Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul, right_reflect_fixes A ν hN,
        outer_reflect_neg v ν hν]
    · intro x y he
      simpa using congrArg areaFromMatrix he
  rw [he] at h
  exact h.symm

/-- Differentiating the reflected scalar line gives zero normal derivative
of the matrix density, without assuming convexity or a PDE boundary theorem.
The derivative is represented by the actual Frobenius gradient G. -/
theorem derivative_normal_outer_zero {n k : ℕ} {F : AreaMat n k → ℝ}
    (hInv : AreaInvariant F) (A G : AreaMat n k)
    (hD : HasFDerivAt F (innerSL ℝ G) A)
    (ν : Fin n → ℝ) (hν : ν ⬝ᵥ ν = 1)
    (hN : areaMatrix A *ᵥ ν = 0) (v : Fin k → ℝ) :
    ⟪G,areaFromMatrix (Matrix.vecMulVec v ν)⟫_ℝ = 0 := by
  let V := areaFromMatrix (Matrix.vecMulVec v ν)
  let g : ℝ → ℝ := fun t => F (A+t • V)
  have hline : HasDerivAt (fun t : ℝ => A+t • V) V 0 := by
    convert (hasDerivAt_const (0:ℝ) A).add ((hasDerivAt_id (0:ℝ)).smul_const V) using 1
    · rfl
    · simp
  have hd : HasDerivAt g ⟪G,V⟫_ℝ 0 := by
    have hh := hD.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact hh
  have hneg : HasDerivAt (fun t => g (-t)) (-⟪G,V⟫_ℝ) 0 := by
    have hh := hd.comp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (by simp)
    convert hh using 1
    · rfl
    · simp
  have he : (fun t => g (-t)) = g := by
    funext t
    exact (even_normal_line hInv A ν hν hN v t).symm
  rw [he] at hneg
  have hh := hd.unique hneg
  change ⟪G,V⟫_ℝ = 0
  linarith

lemma inner_outer_row {n k : ℕ} (G : AreaMat n k) (ν : Fin n → ℝ) (i : Fin k) :
    ⟪G,areaFromMatrix (Matrix.vecMulVec (Pi.single i 1) ν)⟫_ℝ =
      (areaMatrix G *ᵥ ν) i := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct,areaMatrix,areaFromMatrix,Matrix.vecMulVec_apply]
  -- The product coordinates are the actual Frobenius coordinates.
  simp [Pi.single_apply,mul_comm]

/-- Pointwise zero normal flux of the density gradient. -/
theorem right_reflection_normal_zero {n k : ℕ} {F : AreaMat n k → ℝ}
    (hInv : AreaInvariant F) (A G : AreaMat n k)
    (hD : HasFDerivAt F (innerSL ℝ G) A)
    (ν : Fin n → ℝ) (hν : ν ⬝ᵥ ν = 1)
    (hN : areaMatrix A *ᵥ ν = 0) :
    areaMatrix G *ᵥ ν = 0 := by
  funext i
  rw [← inner_outer_row G ν i]
  exact derivative_normal_outer_zero hInv A G hD ν hν hN (Pi.single i 1)

/-- The same zero normal flux for arbitrary (including zero) normals,
so the unnormalized outward radial vector x−c may be used on a ball. -/
theorem right_reflection_normal_zero_any {n k : ℕ} {F : AreaMat n k → ℝ}
    (hInv : AreaInvariant F) (A G : AreaMat n k)
    (hD : HasFDerivAt F (innerSL ℝ G) A)
    (ν : Fin n → ℝ) (hN : areaMatrix A *ᵥ ν = 0) :
    areaMatrix G *ᵥ ν = 0 := by
  by_cases hz : ν = 0
  · simp [hz]
  let d := Real.sqrt (ν ⬝ᵥ ν)
  have hnn : 0 ≤ ν ⬝ᵥ ν := sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hp : 0 < ν ⬝ᵥ ν := lt_of_le_of_ne hnn (Ne.symm (fun h => hz (dotProduct_self_eq_zero.mp h)))
  have hd : 0 < d := Real.sqrt_pos.2 hp
  have hs : d^2 = ν ⬝ᵥ ν := Real.sq_sqrt hnn
  let e := d⁻¹ • ν
  have he : e ⬝ᵥ e = 1 := by
    change (d⁻¹ • ν) ⬝ᵥ (d⁻¹ • ν) = 1
    rw [smul_dotProduct,dotProduct_smul,← hs]
    simp only [smul_eq_mul]
    field_simp [hd.ne']
  have hAe : areaMatrix A *ᵥ e = 0 := by
    change areaMatrix A *ᵥ (d⁻¹ • ν) = 0
    rw [Matrix.mulVec_smul,hN,smul_zero]
  have hG := right_reflection_normal_zero hInv A G hD e he hAe
  change areaMatrix G *ᵥ (d⁻¹ • ν) = 0 at hG
  rw [Matrix.mulVec_smul] at hG
  exact (smul_eq_zero.mp hG).resolve_left (inv_ne_zero hd.ne')

/-- The excess gradient G−A also annihilates the normal. -/
theorem right_reflection_excess_zero {n k : ℕ} {F : AreaMat n k → ℝ}
    (hInv : AreaInvariant F) (A G : AreaMat n k)
    (hD : HasFDerivAt F (innerSL ℝ G) A)
    (ν : Fin n → ℝ) (hN : areaMatrix A *ᵥ ν = 0) :
    areaMatrix (G-A) *ᵥ ν = 0 := by
  have hG := right_reflection_normal_zero_any hInv A G hD ν hN
  have he : areaMatrix (G-A) = areaMatrix G-areaMatrix A := by ext i j; rfl
  rw [he,Matrix.sub_mulVec,hG,hN,sub_zero]

#print axioms radial_clip_density
#print axioms right_reflection_excess_zero

end
end DeGiorgiCartesian
