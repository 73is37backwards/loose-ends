module
public import problems.fejes_toth_affine_cap.lean.Pointwise
public import problems.fejes_toth_affine_cap.lean.Weighted
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set Filter
open scoped Interval

lemma root_continuousOn {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun r : ℝ => r / Real.sqrt (radicand s r)) (Icc 0 1) := by
  have hq : Continuous (radicand s) := by unfold radicand; fun_prop
  exact continuous_id.continuousOn.div hq.continuousOn.sqrt
    (fun r hr => (Real.sqrt_pos.2 (radicand_pos hs hr)).ne')

lemma volume_integrable {H : ℝ} {g : ℝ → ℝ} (hg : Admissible H g) :
    IntervalIntegrable (fun r : ℝ => r ^ 2 * g r) volume 0 1 :=
  monotone_weight_integrable g (fun r => r ^ 2) hg.mono (by fun_prop)

/-- The integrated calibration for every bounded monotone slope, including
nonsmooth caps. The weighted derivative bound is proved in `Weighted`. -/
theorem integrated_majorant {H s : ℝ} {g : ℝ → ℝ} (hH : 0 < H) (hs : 0 < s)
    (hg : Admissible H g) :
    4 * Real.sqrt (H * s) * areaIntegral g ≤ H * s ^ 2 -
      3 * (s ^ 2 - 1) * volumeIntegral g + 2 * (H * s) * rootIntegral s := by
  have hi_g : IntervalIntegrable g volume 0 1 := by
    simpa [uIcc_of_le zero_le_one] using
      (show MonotoneOn g (uIcc (0 : ℝ) 1) from by simpa [uIcc_of_le zero_le_one] using hg.mono).intervalIntegrable
  have hwcont : Continuous (weight s) := by unfold weight radicand; fun_prop
  have hi_w := monotone_deriv_weight_integrable g (weight s) hg.mono hwcont.continuousOn
  have hi_r : IntervalIntegrable (fun r : ℝ => r / Real.sqrt (radicand s r)) volume 0 1 :=
    (root_continuousOn hs).intervalIntegrable_of_Icc zero_le_one
  have hi_v := volume_integrable hg
  let C := 4 * Real.sqrt (H * s)
  let M : ℝ → ℝ := fun r => g r + weight s r * deriv g r + 2 * (H * s) * (r / Real.sqrt (radicand s r))
  have hC : 0 < C := by dsimp [C]; positivity
  have hi_M : IntervalIntegrable M volume 0 1 := (hi_g.add hi_w).add (hi_r.const_mul _)
  have hgm : AEMeasurable g (volume.restrict (uIoc (0 : ℝ) 1)) :=
    hi_g.def'.aestronglyMeasurable.aemeasurable
  have hma : AEMeasurable (areaIntegrand g) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    unfold areaIntegrand
    exact (((measurable_id.pow_const 3).aemeasurable.mul hgm).mul
      (measurable_deriv g).aemeasurable).sqrt.sqrt
  have hpw (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : C * areaIntegrand g r ≤ M r := by
    have hr' := Ioo_subset_Icc_self hr
    have h := pointwise_majorant hH hs hr' (hg.nonneg r hr') (monotone_deriv_nonneg g hg.mono hr)
    convert h using 1 <;> simp only [C, areaIntegrand, M, mul_div_assoc]
  have hi_L : IntervalIntegrable (fun r => C * areaIntegrand g r) volume 0 1 := by
    apply hi_M.mono_fun' (aemeasurable_const.mul hma).aestronglyMeasurable
    have hmem := ae_restrict_mem (μ := volume) (measurableSet_uIoc : MeasurableSet (uIoc (0 : ℝ) 1))
    filter_upwards [hmem, ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with r hr hne
    rw [uIoc_of_le zero_le_one] at hr
    have hri : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    rw [Real.norm_eq_abs]
    change |C * areaIntegrand g r| ≤ M r
    have hpos : 0 ≤ areaIntegrand g r := Real.sqrt_nonneg _
    rw [abs_of_nonneg (mul_nonneg hC.le hpos)]
    exact hpw r hri
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi_L hi_M hpw
  change (∫ r in (0 : ℝ)..1, C * areaIntegrand g r) ≤ ∫ r in (0 : ℝ)..1, M r at hmono
  rw [intervalIntegral.integral_const_mul] at hmono
  have hM : (∫ r in (0 : ℝ)..1, M r) =
      (∫ r in (0 : ℝ)..1, g r) + (∫ r in (0 : ℝ)..1, weight s r * deriv g r) +
      2 * (H * s) * rootIntegral s := by
    unfold M rootIntegral
    rw [intervalIntegral.integral_add (hi_g.add hi_w) (hi_r.const_mul _),
      intervalIntegral.integral_add hi_g hi_w, intervalIntegral.integral_const_mul]
  rw [hM] at hmono
  have hdcont : ContinuousOn (deriv (weight s)) (Icc 0 1) := by
    rw [show deriv (weight s) = fun r => 1 + 3 * (s ^ 2 - 1) * r ^ 2 from funext (weight_deriv s)]
    fun_prop
  have hb := weighted_monotone_deriv_bound g (weight s) H hg.mono hg.nonneg hg.le_height
    (fun r hr => weight_nonneg hs hr) (fun r _ => (weight_derivative s r).differentiableAt) hdcont
  rw [weight_one] at hb
  have hd : (∫ r in (0 : ℝ)..1, deriv (weight s) r * g r) =
      (∫ r in (0 : ℝ)..1, g r) + 3 * (s ^ 2 - 1) * volumeIntegral g := by
    simp only [weight_deriv]
    calc
      _ = ∫ r in (0 : ℝ)..1, g r + (3 * (s ^ 2 - 1)) * (r ^ 2 * g r) := by
        congr 1
        funext r
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add hi_g (hi_v.const_mul _), intervalIntegral.integral_const_mul]
        rfl
  rw [hd] at hb
  change C * areaIntegral g ≤ _ at hmono
  dsimp [C] at hmono
  linarith

end FejesCap
