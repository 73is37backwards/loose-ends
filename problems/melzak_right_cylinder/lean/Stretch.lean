module
public import problems.melzak_right_cylinder.lean.Frame
public import problems.melzak_right_cylinder.lean.Scales
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

namespace MelzakCylinder

open Finset
open scoped RealInnerProductSpace

noncomputable section

/-- The exponentially anisotropic positive diagonal change of coordinates.
The j-th axis is stretched by √(2^j), so the squared stretches have ratio 2. -/
def stretch (n : ℕ) : E n ≃ₗ[ℝ] E n where
  toFun := fun u => WithLp.toLp 2 (fun j : Fin n => Real.sqrt ((2:ℝ)^j.val)*u j)
  invFun := fun u => WithLp.toLp 2 (fun j : Fin n => (Real.sqrt ((2:ℝ)^j.val))⁻¹*u j)
  left_inv := by
    intro u
    apply PiLp.ext
    intro j
    change (Real.sqrt ((2:ℝ)^j.val))⁻¹*(Real.sqrt ((2:ℝ)^j.val)*u j) = u j
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  right_inv := by
    intro u
    apply PiLp.ext
    intro j
    change Real.sqrt ((2:ℝ)^j.val)*((Real.sqrt ((2:ℝ)^j.val))⁻¹*u j) = u j
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  map_add' := by
    intro u v
    apply PiLp.ext
    intro j
    change Real.sqrt ((2:ℝ)^j.val)*(u j+v j) =
      Real.sqrt ((2:ℝ)^j.val)*u j+Real.sqrt ((2:ℝ)^j.val)*v j
    ring
  map_smul' := by
    intro c u
    apply PiLp.ext
    intro j
    change Real.sqrt ((2:ℝ)^j.val)*(c*u j) = c*(Real.sqrt ((2:ℝ)^j.val)*u j)
    ring

@[simp] theorem stretch_apply (n : ℕ) (u : E n) (j : Fin n) :
    stretch n u j = Real.sqrt ((2:ℝ)^j.val)*u j := rfl

@[simp] theorem stretch_symm_apply (n : ℕ) (u : E n) (j : Fin n) :
    (stretch n).symm u j = (Real.sqrt ((2:ℝ)^j.val))⁻¹*u j := rfl

/-- The actual map is self-adjoint in the standard Euclidean metric. -/
theorem stretch_selfAdjoint (n : ℕ) (u v : E n) :
    inner ℝ (stretch n u) v = inner ℝ u (stretch n v) := by
  rw [euclidean_inner_sum,euclidean_inner_sum]
  simp_rw [stretch_apply]
  apply sum_congr rfl
  intro j _
  ring

/-- For every unit cylinder direction, some coordinate of its inverse image
has the required geometric-scale product lower bound. -/
theorem stretch_unit_max {n : ℕ} (hn : 0<n) (u : E n) (hu : ‖u‖=1) :
    ∃ j : Fin n, 1 ≤ 4*‖stretch n u‖*|(stretch n).symm u j| := by
  let v := (stretch n).symm u
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,_,hmax'⟩ := Finset.exists_max_image (univ : Finset (Fin n))
    (fun i => |v i|) univ_nonempty
  have hmax (i : Fin n) : |v i|≤|v j| := hmax' i (mem_univ _)
  have huv (i : Fin n) : u i=Real.sqrt ((2:ℝ)^i.val)*v i := by
    have he := congrArg (fun z : E n => z i) ((stretch n).apply_symm_apply u)
    change stretch n v i=u i at he
    rw [stretch_apply] at he
    exact he.symm
  have hsumu : ∑ i : Fin n, u i*u i = 1 := by
    rw [← euclidean_inner_sum,real_inner_self_eq_norm_sq,hu]
    norm_num
  have hunit : ∑ i : Fin n, (2:ℝ)^i.val*(v i)^2=1 := by
    calc
      _ = ∑ i : Fin n, u i*u i := by
        apply sum_congr rfl
        intro i _
        rw [huv]
        calc
          _ = (Real.sqrt ((2:ℝ)^i.val))^2*(v i)^2 := by rw [Real.sq_sqrt (by positivity)]
          _ = _ := by ring
      _ = _ := hsumu
  have hw (i : Fin n) : stretch n u i=(2:ℝ)^i.val*v i := by
    rw [stretch_apply,huv,← mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]
  have hw_norm : ‖stretch n u‖ = Real.sqrt (∑ i : Fin n, ((2:ℝ)^i.val*v i)^2) := by
    calc
      _ = Real.sqrt (‖stretch n u‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq,euclidean_inner_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [hw,pow_two]
  have hh := scale_max_coordinate (fun i => v i) j hmax hunit
  rw [← hw_norm] at hh
  exact ⟨j,hh⟩

end
end MelzakCylinder
