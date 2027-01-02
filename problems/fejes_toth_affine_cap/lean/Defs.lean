module
public import Mathlib
@[expose] public section

namespace FejesCap
open MeasureTheory Set

/-- The nonnegative, nondecreasing radial slope of a concave cap in the cone of height `H`.
The cone bound forces the slope to be at most `H`; discontinuities are permitted. -/
structure Admissible (H : ℝ) (g : ℝ → ℝ) : Prop where
  mono : MonotoneOn g (Icc 0 1)
  nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ g r
  le_height : ∀ r ∈ Icc (0 : ℝ) 1, g r ≤ H

noncomputable def radicand (s r : ℝ) : ℝ := 1 + (s ^ 2 - 1) * r ^ 2
noncomputable def weight (s r : ℝ) : ℝ := r * radicand s r
noncomputable def profile (H s r : ℝ) : ℝ := H * s * r / Real.sqrt (radicand s r)
noncomputable def areaIntegrand (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (r ^ 3 * g r * deriv g r))
noncomputable def volumeIntegral (g : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..1, r ^ 2 * g r
noncomputable def areaIntegral (g : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..1, areaIntegrand g r
noncomputable def capVolume (g : ℝ → ℝ) : ℝ := Real.pi * volumeIntegral g
noncomputable def capArea (g : ℝ → ℝ) : ℝ := 2 * Real.pi * areaIntegral g
noncomputable def coneVolume (H : ℝ) : ℝ := Real.pi * H / 3
noncomputable def rootIntegral (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, r / Real.sqrt (radicand s r)

lemma radicand_pos {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < radicand s r := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  by_cases h : s ^ 2 ≥ 1
  · unfold radicand
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg r)]
  · unfold radicand
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sub_nonneg.mpr (le_of_not_ge h))]

lemma weight_nonneg {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ weight s r := mul_nonneg hr.1 (radicand_pos hs hr).le

lemma weight_derivative (s r : ℝ) : HasDerivAt (weight s) (1 + 3 * (s ^ 2 - 1) * r ^ 2) r := by
  have h : HasDerivAt (fun x : ℝ => x * (1 + (s ^ 2 - 1) * x ^ 2))
      (1 * (1 + (s ^ 2 - 1) * r ^ 2) +
        r * (0 + (s ^ 2 - 1) * (2 * r ^ (2 - 1) * 1))) r :=
    (hasDerivAt_id r).mul ((hasDerivAt_const r (1 : ℝ)).add
      (((hasDerivAt_id r).pow 2).const_mul (s ^ 2 - 1)))
  convert h using 1
  · rfl
  · norm_num
    ring

lemma weight_deriv (s r : ℝ) : deriv (weight s) r = 1 + 3 * (s ^ 2 - 1) * r ^ 2 :=
  (weight_derivative s r).deriv

lemma weight_zero (s : ℝ) : weight s 0 = 0 := by simp [weight]
lemma weight_one (s : ℝ) : weight s 1 = s ^ 2 := by simp [weight, radicand]

end FejesCap
