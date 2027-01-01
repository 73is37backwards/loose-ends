module
public import problems.fejes_toth_affine_cap.lean.GeometryDefs
public import problems.fejes_toth_affine_cap.lean.Weighted
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set Filter
open scoped Topology Interval

/-- The right derivative of the negative height, with convenient endpoint values.
The endpoint values can be changed without affecting either integral. -/
noncomputable def radialSlope (H : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if 1 ≤ r then H else derivWithin (-f) (Ioi r) r

lemma radialSlope_interior {H : ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radialSlope H f r = derivWithin (-f) (Ioi r) r := by
  simp [radialSlope, not_le_of_gt hr.1, not_le_of_gt hr.2]

lemma height_one {H : ℝ} {f : ℝ → ℝ} (hf : RadialHeight H f) : f 1 = 0 := by
  have h₁ := hf.nonneg 1 (by norm_num)
  have h₂ := hf.le_cone 1 (by norm_num)
  linarith

lemma right_slope_bounds {H : ℝ} {f : ℝ → ℝ} (hf : RadialHeight H f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 ≤ derivWithin (-f) (Ioi r) r ∧ derivWithin (-f) (Ioi r) r ≤ H := by
  have hri : r ∈ interior (Icc (0 : ℝ) 1) := by simpa [interior_Icc] using hr
  have hc := hf.concave.neg
  constructor
  · rw [hc.rightDeriv_eq_sInf_slope_of_mem_interior hri]
    apply le_csInf
    · refine ⟨slope (-f) r 1, ⟨1, ?_, rfl⟩⟩
      exact ⟨by norm_num, hr.2⟩
    · rintro a ⟨y, ⟨hy, hxy⟩, rfl⟩
      rw [slope_def_field]
      have hn := hf.antitone (Ioo_subset_Icc_self hr) hy hxy.le
      exact div_nonneg (by simpa only [Pi.neg_apply] using sub_nonneg.mpr (neg_le_neg hn))
        (sub_pos.mpr hxy).le
  · have hb := hc.rightDeriv_le_slope_of_mem_interior hri (by norm_num : (1:ℝ) ∈ Icc 0 1) hr.2
    rw [slope_def_field] at hb
    simp only [Pi.neg_apply, height_one hf, neg_zero, zero_sub, neg_neg] at hb
    exact hb.trans ((div_le_iff₀ (sub_pos.mpr hr.2)).2 (hf.le_cone r (Ioo_subset_Icc_self hr)))

/-- The cap constraint is exactly enough to bound its one-sided radial slope by the cone height. -/
theorem radialSlope_admissible {H : ℝ} {f : ℝ → ℝ} (hH : 0 ≤ H) (hf : RadialHeight H f) :
    Admissible H (radialSlope H f) := by
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      0 ≤ radialSlope H f r ∧ radialSlope H f r ≤ H := by
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0]; simp [radialSlope, hH]
    rcases eq_or_lt_of_le hr.2 with h1 | h1
    · rw [h1]; norm_num [radialSlope, hH]
    exact radialSlope_interior ⟨h0,h1⟩ ▸ right_slope_bounds hf ⟨h0,h1⟩
  refine ⟨?_, fun r hr => (hbound r hr).1, fun r hr => (hbound r hr).2⟩
  intro x hx y hy hxy
  by_cases hx0 : x ≤ 0
  · rw [show radialSlope H f x = 0 by simp [radialSlope, hx0] ]
    exact (hbound y hy).1
  by_cases hy1 : 1 ≤ y
  · rw [show radialSlope H f y = H by simp [radialSlope, (by linarith : ¬ y ≤ 0), hy1] ]
    exact (hbound x hx).2
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge hx0, lt_of_le_of_lt hxy (lt_of_not_ge hy1)⟩
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx'.1 hxy, lt_of_not_ge hy1⟩
  rw [radialSlope_interior hx', radialSlope_interior hy']
  exact hf.concave.neg.monotoneOn_rightDeriv (by simpa [interior_Icc] using hx')
    (by simpa [interior_Icc] using hy') hxy

lemma height_secant {H : ℝ} {f : ℝ → ℝ} (hf : RadialHeight H f)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x < y) :
    f x - f y ≤ H * (y - x) := by
  have hx1 : x < 1 := hxy.trans_le hy.2
  have h := hf.concave.neg.slope_mono hx
    (show y ∈ Icc (0 : ℝ) 1 \ {x} from ⟨hy, by simpa using hxy.ne'⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 \ {x} from ⟨by norm_num, by simpa using hx1.ne'⟩) hy.2
  simp only [slope_def_field, Pi.neg_apply, height_one hf, neg_zero, zero_sub, neg_neg] at h
  have hb : (f x - f y) / (y - x) ≤ H := by
    have he : -f y - -f x = f x - f y := by ring
    rw [← he]
    exact h.trans ((div_le_iff₀ (sub_pos.mpr hx1)).2 (hf.le_cone x hx))
  exact (div_le_iff₀ (sub_pos.mpr hxy)).1 hb

lemma height_lipschitz {H : ℝ} {f : ℝ → ℝ} (hH : 0 ≤ H) (hf : RadialHeight H f) :
    LipschitzOnWith ⟨H,hH⟩ f (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  by_cases hxy : x ≤ y
  · rcases eq_or_lt_of_le hxy with rfl | hxy'
    · simp
    have hn := hf.antitone hx hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hn),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    change f x - f y ≤ H * -(x - y)
    linarith [height_secant hf hx hy hxy']
  · have hyx : y < x := lt_of_not_ge hxy
    have hn := hf.antitone hy hx hyx.le
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hn),
      abs_of_nonneg (sub_nonneg.mpr hyx.le)]
    change -(f x - f y) ≤ H * (x - y)
    linarith [height_secant hf hy hx hyx]

lemma radialSlope_eq_neg_deriv {H : ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ f r) :
    radialSlope H f r = -deriv f r := by
  rw [radialSlope_interior hr]
  exact (hd.hasDerivAt.neg.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi r)

/-- Elementary polar-height volume converted to the slope integral, with no smoothness assumption. -/
theorem radial_height_volume_identity {H : ℝ} {f : ℝ → ℝ} (hH : 0 ≤ H) (hf : RadialHeight H f) :
    2 * (∫ r in (0 : ℝ)..1, r * f r) = volumeIntegral (radialSlope H f) := by
  have hL : LipschitzOnWith ⟨H,hH⟩ f (uIcc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using height_lipschitz hH hf
  have hAC := hL.absolutelyContinuousOnInterval
  have hP : ContDiffOn ℝ 1 (fun r : ℝ => r ^ 2) (uIcc 0 1) := by fun_prop
  have hPAC := hP.absolutelyContinuousOnInterval
  have hb := hPAC.integral_mul_deriv_eq_deriv_mul hAC
  simp only [one_pow, height_one hf, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, sub_zero, zero_sub] at hb
  have hpderiv (r : ℝ) : deriv (fun x : ℝ => x ^ 2) r = 2 * r := by
    simp
  simp_rw [hpderiv] at hb
  have hmult : (∫ r in (0 : ℝ)..1, 2 * r * f r) = 2 * (∫ r in (0 : ℝ)..1, r * f r) := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hmult] at hb
  have hs : (∫ r in (0 : ℝ)..1, r ^ 2 * deriv f r) = -volumeIntegral (radialSlope H f) := by
    unfold volumeIntegral
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hAC.ae_differentiableAt, volume.ae_ne (1 : ℝ)] with r hd hne hr
    rw [uIoc_of_le zero_le_one] at hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    have hrd := hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hr')
    rw [radialSlope_eq_neg_deriv hr' hrd]
    ring
  rw [hs] at hb
  linarith

end FejesCap
