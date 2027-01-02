module

public import problems.fejes_toth_affine_cap.lean.Defs

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace FejesCap

theorem radicand_derivative (s r : ℝ) :
    HasDerivAt (radicand s) (2 * (s^2-1) * r) r := by
  convert (hasDerivAt_const r (1 : ℝ)).add
    (((hasDerivAt_id r).pow 2).const_mul (s^2-1)) using 1
  · rfl
  · norm_num
    ring

theorem radicand_sqrt_derivative {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun x ↦ Real.sqrt (radicand s x))
      ((s^2-1)*r / Real.sqrt (radicand s r)) r := by
  convert (radicand_derivative s r).sqrt (radicand_pos hs hr).ne' using 1
  ring

theorem profile_derivative (H : ℝ) {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (profile H s) (H*s / (Real.sqrt (radicand s r))^3) r := by
  have hq := radicand_pos hs hr
  have hroot := Real.sqrt_pos.2 hq
  have he := Real.sq_sqrt hq.le
  convert (((hasDerivAt_id r).const_mul (H*s)).div (radicand_sqrt_derivative hs hr)
    hroot.ne') using 1
  · rfl
  · field_simp [hroot.ne']
    rw [show (Real.sqrt (radicand s r))^2 = radicand s r from he]
    simp [radicand]
    ring

theorem profile_deriv (H : ℝ) {s r : ℝ} (hs : 0 < s) (hr : r ∈ Icc (0:ℝ) 1) :
    deriv (profile H s) r = H*s / (Real.sqrt (radicand s r))^3 :=
  (profile_derivative H hs hr).deriv

theorem profile_zero (H s : ℝ) : profile H s 0 = 0 := by simp [profile, radicand]

theorem profile_one (H : ℝ) {s : ℝ} (hs : 0 < s) : profile H s 1 = H := by
  have hq : radicand s 1 = s^2 := by simp [radicand]
  unfold profile
  rw [hq, Real.sqrt_sq hs.le]
  field_simp [hs.ne']

theorem profile_admissible {H s : ℝ} (hH : 0 ≤ H) (hs : 0 < s) :
    Admissible H (profile H s) := by
  have hm : MonotoneOn (profile H s) (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun r hr ↦ (profile_derivative H hs hr).continuousAt.continuousWithinAt) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (profile_derivative H hs (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [profile_deriv H hs (Ioo_subset_Icc_self hr)]
      positivity
  refine ⟨hm, ?_, ?_⟩
  · intro r hr
    simpa [profile_zero] using hm (by norm_num : (0:ℝ) ∈ Icc 0 1) hr hr.1
  · intro r hr
    simpa [profile_one H hs] using hm hr (by norm_num : (1:ℝ) ∈ Icc 0 1) hr.2

private theorem radicand_sqrt_continuous (s : ℝ) :
    Continuous (fun x ↦ Real.sqrt (radicand s x)) := by
  unfold radicand
  fun_prop

private theorem root_integrand_continuousOn {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ContinuousOn (fun x ↦ x^k / Real.sqrt (radicand s x)) (Icc (0:ℝ) 1) := by
  exact (continuous_id.pow k).continuousOn.div (radicand_sqrt_continuous s).continuousOn
    (fun x hx ↦ (Real.sqrt_pos.2 (radicand_pos hs hx)).ne')

theorem rootIntegral_eval {s : ℝ} (hs : 0 < s) :
    rootIntegral s = 1/(s+1) := by
  by_cases h : s=1
  · subst s
    unfold rootIntegral radicand
    simp [integral_id]; norm_num
  · have hb : s^2-1 ≠ 0 := by
      intro hz
      have := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : s^2=(1:ℝ)^2)
      rcases this with z|z
      · exact h z
      · linarith
    have hd : ∀ r ∈ uIcc (0:ℝ) 1,
        HasDerivAt (fun t ↦ Real.sqrt (radicand s t)/(s^2-1))
          (r/Real.sqrt (radicand s r)) r := by
      intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      convert (radicand_sqrt_derivative hs hr).div_const (s^2-1) using 1
      field_simp [hb, (Real.sqrt_pos.2 (radicand_pos hs hr)).ne']
    have hi : IntervalIntegrable (fun r ↦ r/Real.sqrt (radicand s r)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le zero_le_one] using root_integrand_continuousOn hs 1
    unfold rootIntegral
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hq : radicand s 1 = s^2 := by simp [radicand]
    rw [hq, Real.sqrt_sq hs.le]
    norm_num [radicand]
    field_simp [hb, (show s+1 ≠ 0 by linarith)]
    ring

private theorem cubic_root_integral_eval {s : ℝ} (hs : 0 < s) :
    (∫ r in (0:ℝ)..1, r^3/Real.sqrt (radicand s r)) = (s+2)/(3*(s+1)^2) := by
  by_cases h : s=1
  · subst s
    simp [radicand, integral_pow]; norm_num
  · have hb : s^2-1 ≠ 0 := by
      intro hz
      have := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : s^2=(1:ℝ)^2)
      rcases this with z|z
      · exact h z
      · linarith
    have hd : ∀ r ∈ uIcc (0:ℝ) 1,
        HasDerivAt (fun t ↦ ((Real.sqrt (radicand s t))^3/3 -
          Real.sqrt (radicand s t))/(s^2-1)^2)
          (r^3/Real.sqrt (radicand s r)) r := by
      intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      have hq := radicand_pos hs hr
      have hroot := Real.sqrt_pos.2 hq
      have hd' := radicand_sqrt_derivative hs hr
      convert (((hd'.pow 3).div_const 3).sub hd').div_const ((s^2-1)^2) using 1
      field_simp [hb, hroot.ne']
      rw [Real.sq_sqrt hq.le]
      simp [radicand]
      ring
    have hi : IntervalIntegrable (fun r ↦ r^3/Real.sqrt (radicand s r)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le zero_le_one] using root_integrand_continuousOn hs 3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hq : radicand s 1 = s^2 := by simp [radicand]
    rw [hq, Real.sqrt_sq hs.le]
    norm_num [radicand]
    field_simp [hb, (show s+1 ≠ 0 by linarith)]
    ring

theorem volumeIntegral_profile (H : ℝ) {s : ℝ} (hs : 0 < s) :
    volumeIntegral (profile H s) = H*s*(s+2)/(3*(s+1)^2) := by
  unfold volumeIntegral
  calc
    _ = ∫ r in (0:ℝ)..1, (H*s)*(r^3/Real.sqrt (radicand s r)) := by
      apply intervalIntegral.integral_congr
      intro r _
      unfold profile
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, cubic_root_integral_eval hs]
      ring

theorem areaIntegrand_profile {H s r : ℝ} (hH : 0 ≤ H) (hs : 0 < s)
    (hr : r ∈ Icc (0:ℝ) 1) :
    areaIntegrand (profile H s) r =
      Real.sqrt (H*s) * (r/Real.sqrt (radicand s r)) := by
  have hA : 0 ≤ H*s := mul_nonneg hH hs.le
  have hq := radicand_pos hs hr
  have hroot := Real.sqrt_pos.2 hq
  let t := Real.sqrt (H*s) * (r/Real.sqrt (radicand s r))
  have ht : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hr.1 hroot.le)
  have he : r^3 * profile H s r * deriv (profile H s) r = (t^2)^2 := by
    rw [profile_deriv H hs hr]
    unfold profile
    dsimp [t]
    field_simp [hroot.ne']
    have h4 : Real.sqrt (H*s)^4 = (H*s)^2 := calc
      _ = (Real.sqrt (H*s)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hA]
    rw [h4]
    ring
  unfold areaIntegrand
  rw [he, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht]

theorem areaIntegral_profile {H : ℝ} (hH : 0 ≤ H) {s : ℝ} (hs : 0 < s) :
    areaIntegral (profile H s) = Real.sqrt (H*s)/(s+1) := by
  unfold areaIntegral
  calc
    _ = ∫ r in (0:ℝ)..1, Real.sqrt (H*s) * (r/Real.sqrt (radicand s r)) := by
      apply intervalIntegral.integral_congr
      intro r hr
      exact areaIntegrand_profile hH hs (by simpa [uIcc_of_le zero_le_one] using hr)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, show (∫ r in (0:ℝ)..1,
        r/Real.sqrt (radicand s r)) = rootIntegral s from rfl, rootIntegral_eval hs]
      ring

end FejesCap
