module

public import problems.fejes_toth_affine_cap.lean.GeometryDefs

@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set Metric
open scoped ENNReal

/-- The radial distribution of planar area restricted to the unit disk. -/
def radialLaw : Measure ℝ :=
  Measure.map (fun x : Base => ‖x‖) ((volume : Measure Base).restrict baseDisk)

def radialDensity : Measure ℝ :=
  (volume.restrict (Icc (0:ℝ) 1)).withDensity (fun r => ENNReal.ofReal (2*Real.pi*r))

private theorem radialLaw_finite : IsFiniteMeasure radialLaw := by
  let _ : IsFiniteMeasure ((volume : Measure Base).restrict baseDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  unfold radialLaw
  infer_instance

private theorem density_interval (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ r in Icc (0:ℝ) a, ENNReal.ofReal (2*Real.pi*r)) = ENNReal.ofReal (Real.pi*a^2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  · exact (continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (by positivity) hx.1

theorem radialLaw_eq_density : radialLaw = radialDensity := by
  let _ := radialLaw_finite
  apply Measure.ext_of_Iic
  intro t
  unfold radialLaw radialDensity
  rw [Measure.map_apply measurable_norm measurableSet_Iic, Measure.restrict_apply (measurable_norm measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases ht : 0≤t
  · let a := min t 1
    have ha : 0≤a := le_min ht (by norm_num)
    have hball : (fun x : Base => ‖x‖)⁻¹' Iic t ∩ baseDisk = closedBall 0 a := by
      ext x
      simp [baseDisk, a, mem_closedBall, dist_zero_right, le_min_iff]
    have hi : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 a := by
      ext x
      simp [a,le_min_iff,and_left_comm]
    rw [hball,hi,density_interval a ha,EuclideanSpace.volume_closedBall_fin_two]
    rw [← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (sq_nonneg a)]
    rw [mul_comm]
  · have hball : (fun x : Base => ‖x‖)⁻¹' Iic t ∩ baseDisk = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
      intro h
      exact ht ((norm_nonneg x).trans h.1)
    have hi : Iic t ∩ Icc (0:ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_empty_iff_false,iff_false]
      intro h
      exact ht (h.2.1.trans h.1)
    simp [hball,hi]

private def clamp (r : ℝ) : ℝ := max 0 (min r 1)
private theorem clamp_mem (r : ℝ) : clamp r ∈ Icc (0:ℝ) 1 := by
  unfold clamp
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
private theorem clamp_eq {r : ℝ} (hr : r∈Icc (0:ℝ) 1) : clamp r=r := by
  unfold clamp
  rw [min_eq_left hr.2,max_eq_right hr.1]
private theorem clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- Volume under a radial height, independently of any curvature formula. -/
theorem geometricVolume_radialBody {H : ℝ} {f : ℝ → ℝ} (hf : RadialHeight H f) :
    geometricVolume (radialBody f) = 2*Real.pi * (∫ r in (0:ℝ)..1, r*f r) := by
  let F : ℝ → ℝ := fun r => f (clamp r)
  have hFm : Measurable F := (show Antitone F from fun _ _ h =>
    hf.antitone (clamp_mem _) (clamp_mem _) (clamp_mono h)).measurable
  have hFe : ∀ r ∈ Icc (0:ℝ) 1, F r=f r := by
    intro r hr
    simp [F,clamp_eq hr]
  have hFn : ∀ r, 0≤F r := fun r => hf.nonneg (clamp r) (clamp_mem r)
  have hBody : radialBody f = {p : Space | p.1 ∈ baseDisk ∧ p.2 ∈ Icc 0 (F ‖p.1‖)} := by
    ext p
    simp only [radialBody,mem_ofPred_eq,baseDisk,mem_closedBall,dist_zero_right,mem_Icc]
    constructor <;> rintro ⟨hn,hz,hf'⟩
    · exact ⟨hn,hz,(hFe _ ⟨norm_nonneg _,hn⟩).symm ▸ hf'⟩
    · exact ⟨hn,hz,(hFe _ ⟨norm_nonneg _,hn⟩) ▸ hf'⟩
  have hmeas : MeasurableSet (radialBody f) := by
    rw [hBody]
    exact measurableSet_region_between_cc measurable_const (hFm.comp measurable_norm)
      isClosed_closedBall.measurableSet
  have hfiber (x : Base) :
      (volume : Measure ℝ) (Prod.mk x ⁻¹' radialBody f) =
        baseDisk.indicator (fun x => ENNReal.ofReal (F ‖x‖)) x := by
    rw [hBody]
    by_cases hx : x∈baseDisk
    · have hpre : Prod.mk x ⁻¹' {p : Space | p.1 ∈ baseDisk ∧ p.2 ∈ Icc 0 (F ‖p.1‖)} =
          Icc 0 (F ‖x‖) := by ext y; simp [hx]
      rw [hpre,Real.volume_Icc,sub_zero,indicator_of_mem hx]
    · have hpre : Prod.mk x ⁻¹' {p : Space | p.1 ∈ baseDisk ∧ p.2 ∈ Icc 0 (F ‖p.1‖)} = ∅ := by
        ext y; simp [hx]
      rw [hpre,measure_empty,indicator_of_notMem hx]
  unfold geometricVolume
  change (((volume : Measure Base).prod (volume : Measure ℝ)) (radialBody f)).toReal = _
  rw [Measure.prod_apply hmeas]
  simp_rw [hfiber]
  have hDisk : MeasurableSet baseDisk := isClosed_closedBall.measurableSet
  rw [lintegral_indicator hDisk]
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (F r)) := hFm.ennreal_ofReal
  rw [← lintegral_map hm measurable_norm]
  change ((∫⁻ r, ENNReal.ofReal (F r) ∂radialLaw).toReal) = _
  rw [radialLaw_eq_density]
  unfold radialDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  have he : (∫⁻ r in Icc (0:ℝ) 1, ENNReal.ofReal (2*Real.pi*r)*ENNReal.ofReal (F r)) =
      ∫⁻ r in Icc (0:ℝ) 1, ENNReal.ofReal (2*Real.pi*r*f r) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hr.1),hFe r hr]
  simp only [Pi.mul_apply]
  rw [he,← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    · simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact mul_nonneg (mul_nonneg (by positivity) hr.1) (hf.nonneg r hr)
  · -- f is antitone and bounded on the closed interval, hence integrable there.
    have hi : IntegrableOn f (Icc (0:ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1)).1
        (AntitoneOn.intervalIntegrable (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hf.antitone))
    have hc : ContinuousOn (fun r : ℝ => 2*Real.pi*r) (Icc 0 1) := by fun_prop
    exact hi.continuousOn_mul hc isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (mul_nonneg (by positivity) hr.1) (hf.nonneg r hr)

end FejesCap
