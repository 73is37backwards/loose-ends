module
public import problems.fejes_toth_affine_cap.lean.Defs
@[expose] public section

namespace FejesCap
open Set

lemma two_root_mul_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

lemma four_root_product_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    4 * Real.sqrt (Real.sqrt (x * y * z ^ 2)) ≤ x + y + 2 * z := by
  rw [Real.sqrt_mul (mul_nonneg hx hy), Real.sqrt_sq_eq_abs, abs_of_nonneg hz]
  have h₁ := two_root_mul_le_add hx hy
  have h₂ := two_root_mul_le_add (Real.sqrt_nonneg (x * y)) hz
  linarith

/-- The decisive pointwise AM-GM calibration. No smoothness of the competing slope is needed. -/
theorem pointwise_majorant {H s r u v : ℝ} (hH : 0 < H) (hs : 0 < s)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 * Real.sqrt (H * s) * Real.sqrt (Real.sqrt (r ^ 3 * u * v)) ≤
      u + weight s r * v + 2 * (H * s) * r / Real.sqrt (radicand s r) := by
  have hq : 0 < radicand s r := radicand_pos hs hr
  have hqroot : 0 < Real.sqrt (radicand s r) := Real.sqrt_pos.2 hq
  have hr0 : 0 ≤ r := hr.1
  have hprod : 0 ≤ r ^ 3 * u * v := by positivity
  have hA : 0 ≤ H * s := (mul_pos hH hs).le
  have hthird : 0 ≤ H * s * r / Real.sqrt (radicand s r) := by positivity
  have ham := four_root_product_le hu (mul_nonneg (weight_nonneg hs hr) hv) hthird
  have heq : u * (weight s r * v) * (H * s * r / Real.sqrt (radicand s r)) ^ 2 =
      (r ^ 3 * u * v) * (H * s) ^ 2 := by
    unfold weight
    field_simp
    rw [Real.sq_sqrt hq.le]
    ring
  rw [heq, Real.sqrt_mul hprod, Real.sqrt_sq_eq_abs, abs_of_nonneg hA,
    Real.sqrt_mul (Real.sqrt_nonneg _)] at ham
  convert ham using 1 <;> ring

end FejesCap
