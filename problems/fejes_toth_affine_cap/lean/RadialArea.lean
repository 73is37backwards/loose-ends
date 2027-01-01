module
public import problems.fejes_toth_affine_cap.lean.RadialSlope
public import problems.fejes_toth_affine_cap.lean.GeometryWitness
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set Filter
open scoped Topology Interval

/-- The polar expression from the classical generalized affine graph-area formula:
radial Hessian eigenvalues are `g/r` and `g'`, and the polar Jacobian is `r`. -/
noncomputable def radialCurvatureArea (H : ℝ) (f : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..1,
    r * Real.sqrt (Real.sqrt ((radialSlope H f r / r) * deriv (radialSlope H f) r))

lemma radial_curvature_integrand {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    r * Real.sqrt (Real.sqrt ((g r / r) * deriv g r)) = areaIntegrand g r := by
  by_cases h0 : r = 0
  · subst r
    simp [areaIntegrand]
  have he : r ^ 3 * g r * deriv g r = (r ^ 2) ^ 2 * ((g r / r) * deriv g r) := by
    field_simp [h0]
  unfold areaIntegrand
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg r),
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Algebraic conversion of the actual graph integral to the optimized slope functional. -/
theorem radial_area_identity (H : ℝ) (f : ℝ → ℝ) :
    radialCurvatureArea H f = capArea (radialSlope H f) := by
  unfold radialCurvatureArea capArea areaIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  exact radial_curvature_integrand hr.1

lemma radialSlope_height_eq_on {H s : ℝ} (hs : 0 < s) :
    EqOn (radialSlope H (heightProfile H s)) (profile H s) (Icc 0 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · rw [← h0, profile_zero]
    simp [radialSlope]
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · rw [h1, profile_one H hs]
    norm_num [radialSlope]
  have h := radialSlope_eq_neg_deriv (H := H) ⟨h0,h1⟩
    (heightProfile_derivative H hs hr).differentiableAt
  rw [heightProfile_deriv H hs hr, neg_neg] at h
  exact h

lemma volumeIntegral_heightProfile (H : ℝ) {s : ℝ} (hs : 0 < s) :
    volumeIntegral (radialSlope H (heightProfile H s)) = volumeIntegral (profile H s) := by
  unfold volumeIntegral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  change r^2 * radialSlope H (heightProfile H s) r = r^2 * profile H s r
  rw [radialSlope_height_eq_on hs hr]

lemma areaIntegral_heightProfile (H : ℝ) {s : ℝ} (hs : 0 < s) :
    areaIntegral (radialSlope H (heightProfile H s)) = areaIntegral (profile H s) := by
  unfold areaIntegral
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (1 : ℝ)] with r hne hr
  rw [uIoc_of_le zero_le_one] at hr
  have hri : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  have he : radialSlope H (heightProfile H s) =ᶠ[𝓝 r] profile H s := by
    filter_upwards [Icc_mem_nhds hri.1 hri.2] with x hx
    exact radialSlope_height_eq_on hs hx
  unfold areaIntegrand
  rw [radialSlope_height_eq_on hs (Ioo_subset_Icc_self hri), he.deriv_eq]

end FejesCap
