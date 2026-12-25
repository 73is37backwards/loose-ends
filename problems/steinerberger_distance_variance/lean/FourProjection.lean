module

public import problems.steinerberger_distance_variance.lean.ProjectionMoments
public import problems.steinerberger_distance_variance.lean.KernelIntegrals
public import problems.steinerberger_distance_variance.lean.ProjectionBridge
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


noncomputable section
namespace DistanceVariance.FourProjection
open Real MeasureTheory Set intervalIntegral ProjectedKernel ProjectionMoments

def density (s : ℝ) : ℝ := ((16/π)*s^2*Real.sqrt (1-s^2))
def angle (z : ℝ) : ℝ := Real.sqrt (1-z^2)
def angleDensity (z : ℝ) : ℝ := (2/π)*angle z

theorem projected_ball_first : (16/π)*(∫ s in (0:ℝ)..1, s^3*Real.sqrt (1-s^2)) = 32/(15*π) := by
  have h : (∫ s in (0:ℝ)..1, s^3*Real.sqrt (1-s^2)) = 2/15 := by
    calc
      _ = ∫ s in Real.sin 0..Real.sin (π/2), s^3*Real.sqrt (1-s^2) := by simp
      _ = ∫ x in (0:ℝ)..(π/2), Real.sin x^3*Real.sqrt (1-Real.sin x^2)*Real.cos x :=
        (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos (by fun_prop)).symm
      _ = ∫ x in (0:ℝ)..(π/2), Real.sin x^3*Real.cos x^2 := by
        refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
        rw [uIoc_of_le (half_pos Real.pi_pos).le, Set.mem_Ioc] at hx
        rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos,hx.1]) hx.2]
        ring
      _ = _ := by
        have h := @integral_sin_pow_odd_mul_cos_pow 0 (π/2) 1 2
        norm_num at h
        rw [h]
        have h' : (fun u : ℝ => u^2*(1-u^2)) = fun u => u^2-u^4 := by ext; ring
        rw [h',intervalIntegral.integral_sub (intervalIntegrable_pow _) (intervalIntegrable_pow _)]
        norm_num
  rw [h]; ring

theorem density_first : (∫ s in Ioc (0:ℝ) 1, s*density s) = 32/(15*π) := by
  rw [← integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [density,show ∀ s : ℝ, s*(16/π*s^2*√(1-s^2))=(16/π)*(s^3*√(1-s^2)) by intro; ring,
    intervalIntegral.integral_const_mul]
  exact projected_ball_first

theorem density_inverse {a : ℝ} : (∫ s in Ioc (0:ℝ) 1, (a^2/(3*s))*density s) =
    (a^2/3)*(16/(3*π)) := by
  have H : Set.EqOn (fun s : ℝ => (a^2/(3*s))*density s)
    (fun s : ℝ => (a^2/3)*((16/π)*(s*Real.sqrt (1-s^2)))) (Ioc 0 1) := by
    intro s hs; dsimp [density]; field_simp [hs.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc H,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
    ← integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [← projected_ball_inverse]

def row (a : ℝ) : ℝ := ∫ s in Ioc (0:ℝ) 1, mean3 s a*density s

theorem row_lower {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    32/(15*π)+(a^2/3)*(16/(3*π))-(16/π)*a^4/60 ≤ row a := by
  rcases ha.eq_or_lt with rfl|ha
  · have H : Set.EqOn (fun s : ℝ => mean3 s 0*density s) (fun s => s*density s) (Ioc 0 1) := by
      intro s hs; simp [mean3,hs.1.le]
    rw [row,setIntegral_congr_fun measurableSet_Ioc H,density_first]; simp
  let f : ℝ → ℝ := fun s => s*density s
  let g : ℝ → ℝ := fun s => (a^2/(3*s))*density s
  let h : ℝ → ℝ := fun s => (max (a-s) 0)^3/(3*s*a)*density s
  have hf : IntegrableOn f (Ioc 0 1) := ((show Continuous f by dsimp [f,density]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg : IntegrableOn g (Ioc 0 1) := by
    let G : ℝ → ℝ := fun s => (a^2/3)*((16/π)*(s*Real.sqrt (1-s^2)))
    have eq : Set.EqOn g G (Ioc 0 1) := by intro s hs; dsimp [g,G,density]; field_simp [hs.1.ne']
    exact (((show Continuous G by dsimp [G]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun eq.symm measurableSet_Ioc
  have hh : IntegrableOn h (Ioc 0 1) := by
    let H : ℝ → ℝ := fun s => ((16/π)/(3*a))*(max (a-s) 0)^3*s*Real.sqrt (1-s^2)
    have eq : Set.EqOn h H (Ioc 0 1) := by intro s hs; dsimp [h,H,density]; field_simp [hs.1.ne',ha.ne']
    exact (((show Continuous H by dsimp [H]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun eq.symm measurableSet_Ioc
  have eq : Set.EqOn (fun s : ℝ => mean3 s a*density s) (fun s => f s+g s-h s) (Ioc 0 1) := by
    intro s hs; dsimp [f,g,h]; rw [cubic_correction hs.1 ha]; ring
  rw [row,setIntegral_congr_fun measurableSet_Ioc eq]
  change _ ≤ ∫ s in Ioc (0:ℝ) 1, (f+g) s-h s
  rw [MeasureTheory.integral_sub (hf.add hg) hh]
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add hf hg]
  rw [show (∫ s in Ioc (0:ℝ) 1, f s) = 32/(15*π) from density_first,
      show (∫ s in Ioc (0:ℝ) 1, g s) = (a^2/3)*(16/(3*π)) from density_inverse]
  have H := projected_ball_remainder ha ha1
  change (∫ s in Ioc (0:ℝ) 1, h s) ≤ _ at H
  linarith

private theorem angle_le_one (z : ℝ) : angle z ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg z])

private theorem angle_nonneg (z : ℝ) : 0 ≤ angle z := Real.sqrt_nonneg _

theorem row_angle_integrable {t : ℝ} (_ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IntegrableOn (fun z => row (Real.sqrt t*angle z)*angleDensity z) (Ioc (-1) 1) := by
  let μ : Measure ℝ := volume.restrict (Ioc (-1) 1)
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let a : ℝ → ℝ := fun z => Real.sqrt t*angle z
  let f : ℝ × ℝ → ℝ := fun w => mean3 w.2 (a w.1)*density w.2*angleDensity w.1
  have ha : Continuous a := by dsimp [a,angle]; fun_prop
  have hd : Continuous density := by unfold density; fun_prop
  have hc : Continuous angleDensity := by unfold angleDensity angle; fun_prop
  have hm : Measurable f := by
    unfold f mean3
    exact (Measurable.mul ((Measurable.ite (measurableSet_le (ha.measurable.comp measurable_fst) measurable_snd)
      (by fun_prop) (by fun_prop))) (hd.measurable.comp measurable_snd)).mul (hc.measurable.comp measurable_fst)
  have hI : Integrable f (μ.prod ν) := by
    apply (integrable_const (μ := μ.prod ν) ((2:ℝ)*(16/π)*(2/π))).mono' hm.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)]
    filter_upwards with z
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have ha0 : 0 ≤ a z := mul_nonneg (Real.sqrt_nonneg _) (angle_nonneg _)
    have ha1 : a z ≤ 1 := (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht1) (angle_nonneg _)).trans (by simpa using angle_le_one _)
    have hb := ProjectionBridge.mean3_bounds hs.1.le ha0
    have hb' : mean3 s (a z) ≤ 2 := by linarith [hs.2]
    have hdens0 : 0 ≤ density s := by unfold density; positivity
    have hsg : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
    have hds := Real.sqrt_le_one.mpr (show 1-s^2 ≤ 1 by nlinarith)
    have hden : density s ≤ 16/π := by
      unfold density; rw [mul_assoc]; apply mul_le_of_le_one_right (by positivity)
      exact (mul_le_mul_of_nonneg_right hsg (Real.sqrt_nonneg _)).trans (by simpa using hds)
    have hang0 : 0 ≤ angleDensity z := by unfold angleDensity; exact mul_nonneg (by positivity) (angle_nonneg _)
    have hang : angleDensity z ≤ 2/π := by unfold angleDensity; exact mul_le_of_le_one_right (by positivity) (angle_le_one _)
    change ‖mean3 s (a z)*density s*angleDensity z‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hb.1 hdens0) hang0)]
    exact mul_le_mul (mul_le_mul hb' hden hdens0 (by norm_num)) hang hang0 (by positivity)
  have H := hI.integral_prod_left
  change Integrable (fun z => ∫ s, mean3 s (a z)*density s*angleDensity z ∂ν) μ at H
  simp_rw [MeasureTheory.integral_mul_const] at H
  exact H

theorem angle_zero : (∫ z in Ioc (-1:ℝ) 1, angleDensity z) = 1 := by
  rw [← integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  unfold angleDensity angle
  rw [intervalIntegral.integral_const_mul]
  exact sphere_norm

theorem angle_two : (∫ z in Ioc (-1:ℝ) 1, angle z^2*angleDensity z) = 3/4 := by
  rw [← integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp_rw [angleDensity,show ∀ z, angle z^2*(2/π*angle z)=(2/π)*angle z^3 by intro; ring,
    intervalIntegral.integral_const_mul]
  exact sphere_U2

theorem angle_four : (∫ z in Ioc (-1:ℝ) 1, angle z^4*angleDensity z) = 5/8 := by
  rw [← integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp_rw [angleDensity,show ∀ z, angle z^4*(2/π*angle z)=(2/π)*angle z^5 by intro; ring,
    intervalIntegral.integral_const_mul]
  exact sphere_U4

/-- Exact scalar consequence of the projection identity. It is enough to use
the range [0,1] of squared radii for the global four-dimensional theorem.
Identification with the actual geometric ball potential is a separate premise. -/
theorem quartic_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    4/5+t/2-t^2/16 ≤ (3*π/8)*(∫ z in Ioc (-1:ℝ) 1,
      row (Real.sqrt t*angle z)*angleDensity z) := by
  let f : ℝ → ℝ := fun z => (32/(15*π)+(t*angle z^2/3)*(16/(3*π))-(16/π)*t^2*angle z^4/60)*angleDensity z
  have hf : IntegrableOn f (Ioc (-1:ℝ) 1) :=
    ((show Continuous f by dsimp [f,angleDensity,angle]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have H := integral_mono_ae hf (row_angle_integrable ht ht1) (by
    filter_upwards with z
    have ha : 0 ≤ Real.sqrt t*angle z := mul_nonneg (Real.sqrt_nonneg _) (angle_nonneg _)
    have hb : Real.sqrt t*angle z ≤ 1 := (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht1) (angle_nonneg _)).trans (by simpa using angle_le_one _)
    have H := row_lower ha hb
    rw [mul_pow,Real.sq_sqrt ht,mul_pow,show Real.sqrt t^4=t^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt ht]] at H
    rw [show (16/π)*(t^2*angle z^4)/60=(16/π)*t^2*angle z^4/60 by ring] at H
    exact mul_le_mul_of_nonneg_right H (by unfold angleDensity; exact mul_nonneg (by positivity) (angle_nonneg _)))
  have hf' : f = fun z => (32/(15*π))*angleDensity z+
      ((t/3)*(16/(3*π)))*(angle z^2*angleDensity z)-
      ((16/π)*t^2/60)*(angle z^4*angleDensity z) := by funext z; dsimp [f]; ring
  rw [hf'] at H
  let f0 : ℝ → ℝ := fun z => (32/(15*π))*angleDensity z
  let f2 : ℝ → ℝ := fun z => ((t/3)*(16/(3*π)))*(angle z^2*angleDensity z)
  let f4 : ℝ → ℝ := fun z => ((16/π)*t^2/60)*(angle z^4*angleDensity z)
  have i0 : IntegrableOn f0 (Ioc (-1:ℝ) 1) :=
    ((show Continuous f0 by dsimp [f0,angleDensity,angle]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn f2 (Ioc (-1:ℝ) 1) :=
    ((show Continuous f2 by dsimp [f2,angleDensity,angle]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have i4 : IntegrableOn f4 (Ioc (-1:ℝ) 1) :=
    ((show Continuous f4 by dsimp [f4,angleDensity,angle]; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  change (∫ z in Ioc (-1:ℝ) 1, (f0+f2) z-f4 z) ≤ _ at H
  rw [MeasureTheory.integral_sub (i0.add i2) i4] at H
  change (∫ z in Ioc (-1:ℝ) 1, f0 z+f2 z)-(∫ z in Ioc (-1:ℝ) 1, f4 z) ≤ _ at H
  rw [MeasureTheory.integral_add i0 i2] at H
  dsimp only [f0,f2,f4] at H
  rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
    angle_zero,angle_two,angle_four] at H
  have h := mul_le_mul_of_nonneg_left H (show 0 ≤ 3*π/8 by positivity)
  apply le_trans _ h
  field_simp [Real.pi_ne_zero]
  ring_nf; exact le_rfl

#print axioms quartic_lower
#print axioms row_lower

end DistanceVariance.FourProjection
