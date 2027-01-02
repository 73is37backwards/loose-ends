module
public import problems.melzak_right_cylinder.lean.Transform
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory
open scoped RealInnerProductSpace BigOperators
noncomputable section

variable {n : ℕ}

/-- Diagonal scaling by nonzero entries on the standard Euclidean coordinates. -/
def diagonalEquiv (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) : E n ≃ₗ[ℝ] E n where
  toFun x := WithLp.toLp 2 (fun i => a i * x i)
  invFun x := WithLp.toLp 2 (fun i => x i / a i)
  left_inv x := by ext i; simp [ha]
  right_inv x := by
    ext i
    change a i * (x i/a i) = x i
    field_simp [ha i]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' t x := by ext i; simp; ring

@[simp] theorem diagonalEquiv_apply (a : Fin n→ℝ) (ha : ∀ i, a i≠0) (x : E n) (i : Fin n) :
    diagonalEquiv a ha x i = a i*x i := rfl

@[simp] theorem diagonalEquiv_symm_apply (a : Fin n→ℝ) (ha : ∀ i, a i≠0) (x : E n) (i : Fin n) :
    (diagonalEquiv a ha).symm x i = x i/a i := rfl

/-- Scale in eigenvector coordinates, then rotate back to the original space. -/
def inverseScale (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ) (ha : ∀ i,a i≠0) :
    E n ≃ₗ[ℝ] E n := (diagonalEquiv a ha).trans b.repr.symm.toLinearEquiv

theorem inverseScale_repr (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,a i≠0) (x : E n) (i : Fin n) : b.repr (inverseScale b a ha x) i = a i*x i := by
  change b.repr (b.repr.symm (diagonalEquiv a ha x)) i = _
  simp

theorem inverseScale_symm_coords (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,a i≠0) (x : E n) (i : Fin n) : (inverseScale b a ha).symm x i = b.repr x i/a i := by
  rfl

theorem inverseScale_axis (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,a i≠0) (i : Fin n) : inverseScale b a ha (EuclideanSpace.basisFun (Fin n) ℝ i) = a i • b i := by
  apply b.repr.injective
  ext j
  rw [inverseScale_repr,map_smul,OrthonormalBasis.repr_self]
  have he : EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i 1 := by
    exact EuclideanSpace.basisFun_apply _ _ _
  rw [he]
  by_cases h : j=i
  · subst j; simp
  · simp [h]

/-- The nonuniform scaling in orthogonal axes satisfies exactly the right-angle
condition in `NormalizedBody`. -/
theorem inverseScale_columns (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,0<a i) (i : Fin n) (x : E n) :
    let T := inverseScale b a (fun i => (ha i).ne')
    let u := EuclideanSpace.basisFun (Fin n) ℝ i
    inner ℝ (T u) (T x) = ‖T u‖^2 * inner ℝ u x := by
  dsimp only
  rw [inverseScale_axis,real_inner_smul_left,← OrthonormalBasis.repr_apply_apply,
    inverseScale_repr,norm_smul,b.norm_eq_one,Real.norm_eq_abs,abs_of_pos (ha i),mul_one,
    EuclideanSpace.basisFun_inner]
  ring

/-- The inverse-coordinate direction appearing when a linear functional is
pulled back through the normalizing map. -/
def pullDirection (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,a i≠0) (u : E n) : E n := b.repr.symm ((diagonalEquiv a ha).symm u)

theorem pullDirection_repr (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,a i≠0) (u : E n) (i : Fin n) : b.repr (pullDirection b a ha u) i=u i/a i := by
  unfold pullDirection
  simp

theorem pullDirection_inner (b : OrthonormalBasis (Fin n) ℝ (E n)) (a : Fin n→ℝ)
    (ha : ∀ i,a i≠0) (u x : E n) :
    inner ℝ u ((inverseScale b a ha).symm x) = inner ℝ (pullDirection b a ha u) x := by
  rw [← b.repr.inner_map_map (pullDirection b a ha u) x]
  simp only [PiLp.inner_apply,Real.inner_apply,inverseScale_symm_coords,pullDirection_repr]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end MelzakCylinder
