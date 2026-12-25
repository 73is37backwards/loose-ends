module

public import problems.steinerberger_distance_variance.lean.FourProjection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section


noncomputable section
namespace DistanceVariance.ProjectedBallLaw
open MeasureTheory Set Metric WithLp
open scoped ENNReal

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := WithLp 2 (E3 × ℝ)

def split : E3 × ℝ ≃ᵐ E4 := MeasurableEquiv.toLp 2 (E3 × ℝ)

theorem slice_integral (g : E3 → ℝ) (hg : Continuous g) :
    (∫ x in ball (0:E4) 1, g x.fst) =
      ∫ y : E3, g y * (2*Real.sqrt (1-‖y‖^2)) := by
  let B : Set E4 := ball 0 1
  let B' : Set (E3 × ℝ) := split ⁻¹' B
  have hp : MeasurePreserving split (volume : Measure (E3 × ℝ)) volume :=
    WithLp.volume_preserving_toLp (U := E3) (V := ℝ)
  have HI := hp.setIntegral_preimage_emb split.measurableEmbedding
    (fun x : E4 => g x.fst) B
  change (∫ x in B', g x.1) = ∫ x in B, g x.fst at HI
  rw [← HI,← integral_indicator (split.measurable measurableSet_ball)]
  have i : IntegrableOn (fun x : E4 => g x.fst) B :=
    ((hg.comp (WithLp.continuous_fst 2 E3 ℝ)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have i' : IntegrableOn (fun x : E3 × ℝ => g x.1) B' := by
    exact (hp.integrableOn_comp_preimage split.measurableEmbedding).mpr i
  have i'' : Integrable (B'.indicator (fun x : E3 × ℝ => g x.1))
      ((volume : Measure E3).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff (split.measurable measurableSet_ball)).mpr i'
  change (∫ x, B'.indicator (fun x : E3 × ℝ => g x.1) x ∂((volume : Measure E3).prod volume)) = _
  rw [integral_prod _ i'']
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  let C : Set ℝ := Ioo (-Real.sqrt (1-‖y‖^2)) (Real.sqrt (1-‖y‖^2))
  have eq : ∀ z : ℝ, (y,z) ∈ B' ↔ z ∈ C := by
    intro z
    change split (y,z) ∈ ball (0:E4) 1 ↔ _
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖y‖^2 + ‖z‖^2 < 1^2 ↔ _
    rw [Real.norm_eq_abs,sq_abs]
    dsimp [C]
    constructor
    · intro h
      have hR : 0 ≤ 1-‖y‖^2 := by nlinarith [sq_nonneg z]
      have hN : |z| < Real.sqrt (1-‖y‖^2) := by
        apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [sq_abs,Real.sq_sqrt hR]; linarith
      exact abs_lt.mp hN
    · intro h
      have hN := abs_lt.mpr h
      have hR : 0 < 1-‖y‖^2 := Real.sqrt_pos.mp ((abs_nonneg z).trans_lt hN)
      have hh := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hN
      rw [sq_abs,Real.sq_sqrt hR.le] at hh
      linarith
  have eq' : (fun z : ℝ => B'.indicator (fun x : E3 × ℝ => g x.1) (y,z)) = C.indicator (fun _ => g y) := by
    funext z; by_cases h : z ∈ C
    · rw [indicator_of_mem ((eq z).mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun hz => h ((eq z).mp hz)),indicator_of_notMem h]
  rw [eq',integral_indicator measurableSet_Ioo,integral_const,Measure.real,Measure.restrict_apply_univ, ← Measure.real,Real.volume_real_Ioo_of_le (by linarith [Real.sqrt_nonneg (1-‖y‖^2)])]
  simp only [smul_eq_mul]
  ring

theorem radial_slice (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in ball (0:E4) 1, f ‖x.fst‖) =
      6 * volume.real (ball (0:E3) 1) * (∫ s in Ioc (0:ℝ) 1, f s*s^2*Real.sqrt (1-s^2)) := by
  change (∫ x in ball (0:E4) 1, (f ∘ fun y : E3 => ‖y‖) x.fst) = _
  rw [slice_integral _ (hf.comp continuous_norm)]
  let F : ℝ → ℝ := fun s => f s * (2*Real.sqrt (1-s^2))
  change (∫ y : E3, F ‖y‖) = _
  rw [integral_fun_norm_addHaar volume F]
  simp only [finrank_euclideanSpace_fin, show 3-1=2 by norm_num, nsmul_eq_mul,smul_eq_mul]
  have h : Set.EqOn (fun s : ℝ => s^2*F s)
      ((Ioc 0 1).indicator (fun s => 2*(f s*s^2*Real.sqrt (1-s^2)))) (Ioi 0) := by
    intro s hs
    by_cases h : s ≤ 1
    · rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) 1 from ⟨hs,h⟩)]; dsimp [F]; ring
    · rw [indicator_of_notMem (show s ∉ Ioc (0:ℝ) 1 from fun hs' => h hs'.2)]
      dsimp [F]; rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [hs,le_of_not_ge h])]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1),integral_const_mul]
  ring

theorem volume_four :
    volume.real (ball (0:E4) 1) = 6*volume.real (ball (0:E3) 1)*(Real.pi/16) := by
  have H := radial_slice (fun _ => (1:ℝ)) continuous_const
  simp only [integral_const,  smul_eq_mul, mul_one,one_mul] at H
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),ProjectionMoments.projected_ball_norm] at H
  simpa only [Measure.real,Measure.restrict_apply_univ] using H

theorem normalized_radial_slice (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in ball (0:E4) 1, f ‖x.fst‖)/volume.real (ball (0:E4) 1) =
      ∫ s in Ioc (0:ℝ) 1, f s*FourProjection.density s := by
  rw [radial_slice f hf, volume_four]
  have h3 : 0 < (volume : Measure E3).real (ball 0 1) := by
    exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
  have h : (fun s : ℝ => f s*FourProjection.density s) =
      fun s => (16/Real.pi)*(f s*s^2*Real.sqrt (1-s^2)) := by funext s; unfold FourProjection.density; ring
  rw [h,integral_const_mul]
  field_simp [Real.pi_ne_zero,h3.ne']

theorem slice_integral_general (g : E3 → ℝ) (hg : IntegrableOn (fun x : E4 => g x.fst) (ball 0 1)) :
    (∫ x in ball (0:E4) 1, g x.fst) =
      ∫ y : E3, g y * (2*Real.sqrt (1-‖y‖^2)) := by
  let B : Set E4 := ball 0 1
  let B' : Set (E3 × ℝ) := split ⁻¹' B
  have hp : MeasurePreserving split (volume : Measure (E3 × ℝ)) volume :=
    WithLp.volume_preserving_toLp (U := E3) (V := ℝ)
  have HI := hp.setIntegral_preimage_emb split.measurableEmbedding
    (fun x : E4 => g x.fst) B
  change (∫ x in B', g x.1) = ∫ x in B, g x.fst at HI
  rw [← HI,← integral_indicator (split.measurable measurableSet_ball)]
  have i : IntegrableOn (fun x : E4 => g x.fst) B := hg
  have i' : IntegrableOn (fun x : E3 × ℝ => g x.1) B' := by
    exact (hp.integrableOn_comp_preimage split.measurableEmbedding).mpr i
  have i'' : Integrable (B'.indicator (fun x : E3 × ℝ => g x.1))
      ((volume : Measure E3).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff (split.measurable measurableSet_ball)).mpr i'
  change (∫ x, B'.indicator (fun x : E3 × ℝ => g x.1) x ∂((volume : Measure E3).prod volume)) = _
  rw [integral_prod _ i'']
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  let C : Set ℝ := Ioo (-Real.sqrt (1-‖y‖^2)) (Real.sqrt (1-‖y‖^2))
  have eq : ∀ z : ℝ, (y,z) ∈ B' ↔ z ∈ C := by
    intro z
    change split (y,z) ∈ ball (0:E4) 1 ↔ _
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖y‖^2 + ‖z‖^2 < 1^2 ↔ _
    rw [Real.norm_eq_abs,sq_abs]
    dsimp [C]
    constructor
    · intro h
      have hR : 0 ≤ 1-‖y‖^2 := by nlinarith [sq_nonneg z]
      have hN : |z| < Real.sqrt (1-‖y‖^2) := by
        apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [sq_abs,Real.sq_sqrt hR]; linarith
      exact abs_lt.mp hN
    · intro h
      have hN := abs_lt.mpr h
      have hR : 0 < 1-‖y‖^2 := Real.sqrt_pos.mp ((abs_nonneg z).trans_lt hN)
      have hh := (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hN
      rw [sq_abs,Real.sq_sqrt hR.le] at hh
      linarith
  have eq' : (fun z : ℝ => B'.indicator (fun x : E3 × ℝ => g x.1) (y,z)) = C.indicator (fun _ => g y) := by
    funext z; by_cases h : z ∈ C
    · rw [indicator_of_mem ((eq z).mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun hz => h ((eq z).mp hz)),indicator_of_notMem h]
  rw [eq',integral_indicator measurableSet_Ioo,integral_const,Measure.real,Measure.restrict_apply_univ, ← Measure.real,Real.volume_real_Ioo_of_le (by linarith [Real.sqrt_nonneg (1-‖y‖^2)])]
  simp only [smul_eq_mul]
  ring

theorem radial_slice_general (f : ℝ → ℝ) (hf : IntegrableOn (fun x : E4 => f ‖x.fst‖) (ball 0 1)) :
    (∫ x in ball (0:E4) 1, f ‖x.fst‖) =
      6 * volume.real (ball (0:E3) 1) * (∫ s in Ioc (0:ℝ) 1, f s*s^2*Real.sqrt (1-s^2)) := by
  change (∫ x in ball (0:E4) 1, (f ∘ fun y : E3 => ‖y‖) x.fst) = _
  rw [slice_integral_general _ hf]
  let F : ℝ → ℝ := fun s => f s * (2*Real.sqrt (1-s^2))
  change (∫ y : E3, F ‖y‖) = _
  rw [integral_fun_norm_addHaar volume F]
  simp only [finrank_euclideanSpace_fin, show 3-1=2 by norm_num, nsmul_eq_mul,smul_eq_mul]
  have h : Set.EqOn (fun s : ℝ => s^2*F s)
      ((Ioc 0 1).indicator (fun s => 2*(f s*s^2*Real.sqrt (1-s^2)))) (Ioi 0) := by
    intro s hs
    by_cases h : s ≤ 1
    · rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) 1 from ⟨hs,h⟩)]; dsimp [F]; ring
    · rw [indicator_of_notMem (show s ∉ Ioc (0:ℝ) 1 from fun hs' => h hs'.2)]
      dsimp [F]; rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [hs,le_of_not_ge h])]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1),integral_const_mul]
  ring

theorem normalized_radial_slice_general (f : ℝ → ℝ) (hf : IntegrableOn (fun x : E4 => f ‖x.fst‖) (ball 0 1)) :
    (∫ x in ball (0:E4) 1, f ‖x.fst‖)/volume.real (ball (0:E4) 1) =
      ∫ s in Ioc (0:ℝ) 1, f s*FourProjection.density s := by
  rw [radial_slice_general f hf, volume_four]
  have h3 : 0 < (volume : Measure E3).real (ball 0 1) := by
    exact ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
  have h : (fun s : ℝ => f s*FourProjection.density s) =
      fun s => (16/Real.pi)*(f s*s^2*Real.sqrt (1-s^2)) := by funext s; unfold FourProjection.density; ring
  rw [h,integral_const_mul]
  field_simp [Real.pi_ne_zero,h3.ne']

/-- Homogeneity and the polar product formula relate moments of projected
sphere lengths to moments of projected ball lengths. -/
theorem sphere_ball_moment (k : ℕ) :
    (∫ x in ball (0:E4) 1, ‖x.fst‖^k) =
      (∫ u : sphere (0:E4) 1, ‖(u:E4).fst‖^k ∂(volume : Measure E4).toSphere) /
      (4+(k:ℝ)) := by
  let μ : Measure E4 := volume
  let f : E4 → ℝ := (ball (0:E4) 1).indicator (fun x => ‖x.fst‖^k)
  calc
    _ = ∫ x, f x ∂μ := by rw [← integral_indicator measurableSet_ball]
    _ = ∫ x : ({0}ᶜ : Set E4), f x ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ x : sphere (0:E4) 1 × Ioi (0:ℝ), f ((x.2:ℝ) • (x.1:E4))
      ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E4-1)) := by
      have H := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun x : sphere (0:E4) 1 × Ioi (0:ℝ) =>
          f ((x.2:ℝ) • (x.1:E4)))
      rw [← H]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      have hh := congrArg Subtype.val ((homeomorphUnitSphereProd E4).symm_apply_apply x)
      simpa only [homeomorphUnitSphereProd_symm_apply_coe] using congrArg f hh.symm
    _ = (∫ u : sphere (0:E4) 1, ‖(u:E4).fst‖^k ∂μ.toSphere) *
      (∫ r : Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun t => t^k) (r:ℝ)
        ∂Measure.volumeIoiPow (Module.finrank ℝ E4-1)) := by
      rw [← integral_prod_mul]
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      have H : ‖(z.2:ℝ) • (z.1:E4)‖ = (z.2:ℝ) := by
        rw [norm_smul,Real.norm_of_nonneg z.2.property.le]; simp
      by_cases h : (z.2:ℝ) < 1
      · have hb : (z.2:ℝ) • (z.1:E4) ∈ ball (0:E4) 1 := by rw [mem_ball,dist_zero_right,H]; exact h
        dsimp only [f]; rw [indicator_of_mem hb,indicator_of_mem (show (z.2:ℝ) ∈ Iio (1:ℝ) from h)]
        change ‖(z.2:ℝ) • (z.1:E4).fst‖^k = _
        rw [norm_smul,Real.norm_of_nonneg z.2.property.le,mul_pow,mul_comm]
      · have hb : (z.2:ℝ) • (z.1:E4) ∉ ball (0:E4) 1 := by rw [mem_ball,dist_zero_right,H]; exact h
        dsimp only [f]; rw [indicator_of_notMem hb,indicator_of_notMem (show (z.2:ℝ) ∉ Iio (1:ℝ) from h),mul_zero]
    _ = _ := by
      have hd : Module.finrank ℝ E4=4 := by
        rw [show Module.finrank ℝ E4=Module.finrank ℝ (E3 × ℝ) from
          (WithLp.linearEquiv 2 ℝ (E3 × ℝ)).finrank_eq,Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
      rw [hd,show 4-1=3 by norm_num]
      have hR : (∫ r : Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun t => t^k) (r:ℝ)
          ∂Measure.volumeIoiPow 3) = 1/(4+(k:ℝ)) := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul]
        · rw [integral_subtype_comap measurableSet_Ioi (fun s : ℝ => (Real.toNNReal (s^3)) • ((Iio (1:ℝ)).indicator (fun t => t^k) s))]
          have eq : Set.EqOn (fun s : ℝ => (Real.toNNReal (s^3)) • ((Iio (1:ℝ)).indicator (fun t => t^k) s))
            ((Ioo 0 1).indicator (fun t : ℝ => t^(3+k))) (Ioi 0) := by
            intro s hs
            dsimp only
            by_cases h : s < 1
            · rw [indicator_of_mem (show s ∈ Iio (1:ℝ) from h), indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hs,h⟩),
                NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (show 0 ≤ s from le_of_lt hs) _),smul_eq_mul, pow_add]
            · rw [indicator_of_notMem (show s ∉ Iio (1:ℝ) from h),
                indicator_of_notMem (show s ∉ Ioo (0:ℝ) 1 from fun hh => h hh.2),
                smul_zero]
          rw [setIntegral_congr_fun measurableSet_Ioi eq,setIntegral_indicator measurableSet_Ioo]
          rw [inter_eq_right.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1),
            Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
          rw [integral_pow]
          norm_num; ring
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal
      rw [hR]
      ring

private theorem sqrt_integral (k : ℕ) :
    (∫ s in (0:ℝ)..1, s^k*Real.sqrt (1-s^2)) =
      (∫ x in (0:ℝ)..(Real.pi/2), Real.sin x^k) -
      (∫ x in (0:ℝ)..(Real.pi/2), Real.sin x^(k+2)) := by
  calc
    _ = ∫ s in Real.sin 0..Real.sin (Real.pi/2), s^k*Real.sqrt (1-s^2) := by simp
    _ = ∫ x in (0:ℝ)..(Real.pi/2), Real.sin x^k*Real.sqrt (1-Real.sin x^2)*Real.cos x :=
      (intervalIntegral.integral_comp_mul_deriv (fun x _ => Real.hasDerivAt_sin x) Real.continuousOn_cos (by fun_prop)).symm
    _ = ∫ x in (0:ℝ)..(Real.pi/2), Real.sin x^k-Real.sin x^(k+2) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (half_pos Real.pi_pos).le, Set.mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos,hx.1]) hx.2, pow_add]
      have h := Real.cos_sq_add_sin_sq x
      nlinarith only [congrArg (fun y => Real.sin x^k*y) h]
    _ = _ := intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..)

private theorem projected_ball_two :
    (∫ s in Ioc (0:ℝ) 1, s^2*FourProjection.density s) = 1/2 := by
  have H := sqrt_integral 4
  have h4 := @integral_sin_pow 0 (Real.pi/2) 2
  have h6 := @integral_sin_pow 0 (Real.pi/2) 4
  norm_num [Real.sin_pi_div_two,Real.cos_pi_div_two,integral_sin_sq] at h4 h6
  rw [h6,h4] at H
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [FourProjection.density,
    show ∀s:ℝ, s^2*(16/Real.pi*s^2*Real.sqrt (1-s^2))=(16/Real.pi)*(s^4*Real.sqrt (1-s^2)) by intro; ring,
    intervalIntegral.integral_const_mul,H]
  field_simp [Real.pi_ne_zero]
  ring

private theorem projected_ball_four :
    (∫ s in Ioc (0:ℝ) 1, s^4*FourProjection.density s) = 5/16 := by
  have H := sqrt_integral 6
  have h4 := @integral_sin_pow 0 (Real.pi/2) 2
  have h6 := @integral_sin_pow 0 (Real.pi/2) 4
  have h8 := @integral_sin_pow 0 (Real.pi/2) 6
  norm_num [Real.sin_pi_div_two,Real.cos_pi_div_two,integral_sin_sq] at h4 h6 h8
  rw [h8,h6,h4] at H
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simp_rw [FourProjection.density,
    show ∀s:ℝ, s^4*(16/Real.pi*s^2*Real.sqrt (1-s^2))=(16/Real.pi)*(s^6*Real.sqrt (1-s^2)) by intro; ring,
    intervalIntegral.integral_const_mul,H]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_sphere_moment (k : ℕ) :
    (∫ u : sphere (0:E4) 1, ‖(u:E4).fst‖^k ∂(volume : Measure E4).toSphere) /
      (volume : Measure E4).toSphere.real univ =
    (4+(k:ℝ))/4 * (∫ s in Ioc (0:ℝ) 1, s^k*FourProjection.density s) := by
  have h := normalized_radial_slice (fun s => s^k) (by fun_prop)
  rw [sphere_ball_moment k] at h
  have hd : Module.finrank ℝ E4=4 := by
    rw [show Module.finrank ℝ E4=Module.finrank ℝ (E3 × ℝ) from
      (WithLp.linearEquiv 2 ℝ (E3 × ℝ)).finrank_eq,Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]
  rw [Measure.toSphere_real_apply_univ,hd]
  have h4 : 0 < (volume : Measure E4).real (ball 0 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
  rw [← h]
  field_simp [h4.ne',show (4:ℝ)+k ≠ 0 by positivity]
  norm_num

theorem actual_EU :
    (∫ u : sphere (0:E4) 1, ‖(u:E4).fst‖ ∂(volume : Measure E4).toSphere) /
      (volume : Measure E4).toSphere.real univ = 8/(3*Real.pi) := by
  have H := normalized_sphere_moment 1
  norm_num at H
  rw [FourProjection.density_first] at H
  rw [Measure.toSphere_real_apply_univ,H]; ring

theorem actual_EU2 :
    (∫ u : sphere (0:E4) 1, ‖(u:E4).fst‖^2 ∂(volume : Measure E4).toSphere) /
      (volume : Measure E4).toSphere.real univ = 3/4 := by
  have H := normalized_sphere_moment 2
  rw [H,projected_ball_two]; norm_num

theorem actual_EU4 :
    (∫ u : sphere (0:E4) 1, ‖(u:E4).fst‖^4 ∂(volume : Measure E4).toSphere) /
      (volume : Measure E4).toSphere.real univ = 5/8 := by
  have H := normalized_sphere_moment 4
  rw [H,projected_ball_four]; norm_num

#print axioms actual_EU
#print axioms actual_EU2
#print axioms actual_EU4
#print axioms normalized_radial_slice
#print axioms sphere_ball_moment
#print axioms slice_integral
#print axioms radial_slice

end DistanceVariance.ProjectedBallLaw
