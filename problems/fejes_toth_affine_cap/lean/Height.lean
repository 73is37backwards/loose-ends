module

public import problems.fejes_toth_affine_cap.lean.Witness

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace FejesCap

/-- Rationalized height of the optimizing convex quadric cap, regular also at s=1. -/
def heightProfile (H s r : ℝ) : ℝ :=
  H*s*(1-r^2)/(s+Real.sqrt (radicand s r))

theorem heightProfile_one (H s : ℝ) : heightProfile H s 1 = 0 := by
  simp [heightProfile]

theorem heightProfile_derivative (H : ℝ) {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (heightProfile H s) (-profile H s r) r := by
  have hq := radicand_pos hs hr
  have hroot := Real.sqrt_pos.2 hq
  have he := Real.sq_sqrt hq.le
  have hden : 0 < s+Real.sqrt (radicand s r) := add_pos hs hroot
  have hn := ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow 2)).const_mul (H*s)
  have hd := (hasDerivAt_const r s).add (radicand_sqrt_derivative hs hr)
  convert hn.div hd hden.ne' using 1
  · rfl
  · unfold profile
    norm_num
    field_simp [hroot.ne', hden.ne']
    have he' : Real.sqrt (radicand s r)^2 = 1+(s^2-1)*r^2 := he
    linear_combination (H*r)*he'

theorem heightProfile_deriv (H : ℝ) {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    deriv (heightProfile H s) r = -profile H s r :=
  (heightProfile_derivative H hs hr).deriv

theorem heightProfile_continuousOn (H : ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (heightProfile H s) (Icc 0 1) :=
  fun _r hr ↦ (heightProfile_derivative H hs hr).continuousAt.continuousWithinAt

theorem heightProfile_eq_integral (H : ℝ) {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    heightProfile H s r = ∫ t in r..1, profile H s t := by
  have hsub : uIcc r 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hr.2]
    exact Icc_subset_Icc_left hr.1
  have hi : IntervalIntegrable (profile H s) volume r 1 :=
    (show ContinuousOn (profile H s) (Icc (0:ℝ) 1) from
      fun t ht ↦ (profile_derivative H hs ht).continuousAt.continuousWithinAt).mono hsub
        |>.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ heightProfile_derivative H hs (hsub ht)) hi.neg
  rw [intervalIntegral.integral_neg, heightProfile_one] at h
  linarith

theorem heightProfile_nonneg {H s r : ℝ} (hH : 0 ≤ H) (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ heightProfile H s r := by
  have hq := radicand_pos hs hr
  have hr2 : r^2 ≤ 1 := by nlinarith [hr.1, hr.2]
  unfold heightProfile
  exact div_nonneg (mul_nonneg (mul_nonneg hH hs.le) (sub_nonneg.mpr hr2))
    (add_nonneg hs.le (Real.sqrt_nonneg _))

theorem heightProfile_le_cone {H s r : ℝ} (hH : 0 ≤ H) (hs : 0 < s)
    (hr : r ∈ Icc (0:ℝ) 1) : heightProfile H s r ≤ H*(1-r) := by
  have hq := radicand_pos hs hr
  have hroot := Real.sqrt_pos.2 hq
  have hden : 0 < s+Real.sqrt (radicand s r) := add_pos hs hroot
  have hr2 : r^2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hsr : 0 ≤ s*r := mul_nonneg hs.le hr.1
  have hle : s*r ≤ Real.sqrt (radicand s r) := by
    by_contra! h
    have := sq_lt_sq' (by linarith : -(s*r) < Real.sqrt (radicand s r)) h
    rw [Real.sq_sqrt hq.le] at this
    unfold radicand at this
    nlinarith
  unfold heightProfile
  apply (div_le_iff₀ hden).2
  have hp := mul_nonneg (mul_nonneg hH (sub_nonneg.mpr hr.2)) (sub_nonneg.mpr hle)
  linarith

theorem heightProfile_antitone {H s : ℝ} (hH : 0 ≤ H) (hs : 0 < s) :
    AntitoneOn (heightProfile H s) (Icc (0:ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (heightProfile_continuousOn H hs) ?_ ?_
  · intro r hr
    rw [interior_Icc] at hr
    exact (heightProfile_derivative H hs (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [heightProfile_deriv H hs (Ioo_subset_Icc_self hr)]
    exact neg_nonpos.mpr ((profile_admissible hH hs).nonneg r (Ioo_subset_Icc_self hr))

theorem heightProfile_concave {H s : ℝ} (hH : 0 ≤ H) (hs : 0 < s) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (heightProfile H s) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) (heightProfile_continuousOn H hs)
  · intro r hr
    rw [interior_Icc] at hr
    exact (heightProfile_derivative H hs (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Icc] at hx hy
    rw [heightProfile_deriv H hs (Ioo_subset_Icc_self hx),
      heightProfile_deriv H hs (Ioo_subset_Icc_self hy)]
    exact neg_le_neg ((profile_admissible hH hs).mono (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hy) hxy)

theorem heightProfile_paraboloid (H r : ℝ) :
    heightProfile H 1 r = H*(1-r^2)/2 := by norm_num [heightProfile, radicand]

/-- Every non-parabolic optimizing height lies on the indicated quadratic surface.
For s≠1 this is a genuine degree-two equation in height and the radial coordinate. -/
theorem heightProfile_quadric {H s r : ℝ} (hH : 0 < H) (hs : 0 < s)
    (hr : r ∈ Icc (0:ℝ) 1) :
    (s - (s^2-1)*heightProfile H s r/(H*s))^2 = radicand s r := by
  have hq := radicand_pos hs hr
  have hroot := Real.sqrt_pos.2 hq
  have he := Real.sq_sqrt hq.le
  have hden : 0 < s+Real.sqrt (radicand s r) := add_pos hs hroot
  have hA : 0 < H*s := mul_pos hH hs
  have hlin : s - (s^2-1)*heightProfile H s r/(H*s) = Real.sqrt (radicand s r) := by
    unfold heightProfile
    field_simp [hs.ne', hH.ne', hden.ne']
    have he' : Real.sqrt (radicand s r)^2 = 1+(s^2-1)*r^2 := he
    linear_combination -he'
  rw [hlin, he]

end FejesCap
