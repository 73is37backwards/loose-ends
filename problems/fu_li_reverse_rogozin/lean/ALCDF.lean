module

public import problems.fu_li_reverse_rogozin.lean.AsymLaplace
public import problems.fu_li_reverse_rogozin.lean.QuantileTransport

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal

theorem al_integrable {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) :
    Integrable (alDensity a b) volume := by
  let _ := al_probability a b
  have H := congrArg (fun μ:Measure ℝ=>μ univ) (alLaw_density ha hb hab)
  rw [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
  exact ⟨(alDensity_measurable a b).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (alDensity_nonneg ha hb))).2 (by rw [←H]; exact ENNReal.one_lt_top)⟩

theorem al_integral {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) :
    ∫ x, alDensity a b x=1 := by
  let _ := al_probability a b
  have H := congrArg (fun μ:Measure ℝ=>μ univ) (alLaw_density ha hb hab)
  rw [measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (alDensity_nonneg ha hb)) (al_integrable ha hb hab).aestronglyMeasurable,←H,ENNReal.toReal_one]

theorem al_left_density {a b y:ℝ} (ha:0≤a) (hb:0<b) (hy:y<0) :
    alDensity a b y = Real.exp (y/b)/(a+b) := by
  by_cases h:a=0
  · subst a
    unfold alDensity
    rw [ite_eq_left rfl,signedGamma,gamma,ite_eq_left (div_nonneg_of_nonpos hy.le (neg_nonpos.mpr hb.le)),abs_neg,abs_of_pos hb]
    simp [div_neg,neg_neg]
  · simp [alDensity,h,hb.ne',not_le.mpr hy]

theorem al_right_density {a b y:ℝ} (ha:0<a) (hb:0≤b) (hy:0<y) :
    alDensity a b y = Real.exp (-y/a)/(a+b) := by
  by_cases h:b=0
  · subst b
    unfold alDensity
    rw [ite_eq_right ha.ne',ite_eq_left rfl,signedGamma,gamma,ite_eq_left (div_nonneg hy.le ha.le),abs_of_pos ha]
    simp [neg_div]
  · simp [alDensity,h,ha.ne',hy.le]

theorem al_left_zero {a y:ℝ} (ha:0<a) (hy:y<0) :
    alDensity a 0 y=0 := by
  unfold alDensity
  rw [ite_eq_right ha.ne',ite_eq_left rfl,signedGamma,gamma,ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos hy ha)),zero_div]

theorem al_right_zero {b y:ℝ} (hb:0<b) (hy:0<y) :
    alDensity 0 b y=0 := by
  unfold alDensity
  rw [ite_eq_left rfl,signedGamma,gamma,ite_eq_right (not_le.mpr (div_neg_of_pos_of_neg hy (neg_neg_of_pos hb))),zero_div]

/-- Exact left-tail and right-tail formulae, also when the corresponding
exponential component degenerates into a point mass. -/
theorem al_left_mass {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) {x:ℝ} (hx:x≤0) :
    leftMass (alDensity a b) x = b/(a+b)*Real.exp (x/b) := by
  unfold leftMass
  by_cases hb0:b=0
  · subst b
    have ha':0<a:=by linarith
    rw [integral_Iic_eq_integral_Iio]
    have H := setIntegral_congr_fun (μ:=volume) measurableSet_Iio (fun y hy=> al_left_zero ha' (hy.trans_le hx))
    rw [H]
    simp
  · have hb':0<b:=lt_of_le_of_ne hb (Ne.symm hb0)
    rw [integral_Iic_eq_integral_Iio]
    have HE : (∫ y in Iio x, alDensity a b y)=∫ y in Iio x, Real.exp (b⁻¹*y)/(a+b) := by
      apply setIntegral_congr_fun measurableSet_Iio
      intro y hy
      rw [al_left_density ha hb' (hy.trans_le hx)]
      congr 2
      ring
    rw [HE,integral_div,←integral_Iic_eq_integral_Iio,integral_exp_mul_Iic (inv_pos.mpr hb')]
    rw [inv_mul_eq_div]
    field_simp [hb0,hab.ne']

theorem al_right_mass {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) {x:ℝ} (hx:0≤x) :
    rightMass (alDensity a b) x = a/(a+b)*Real.exp (-x/a) := by
  unfold rightMass
  by_cases ha0:a=0
  · subst a
    have hb':0<b:=by linarith
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy=>al_right_zero hb' (hx.trans_lt hy))]
    simp
  · have ha':0<a:=lt_of_le_of_ne ha (Ne.symm ha0)
    have HE : (∫ y in Ioi x, alDensity a b y)=∫ y in Ioi x, Real.exp (-(a⁻¹)*y)/(a+b) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      rw [al_right_density ha' hb (hx.trans_lt hy)]
      congr 2
      ring
    rw [HE,integral_div,integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr ha'))]
    have h : -(a⁻¹)*x = -x/a := by ring
    rw [h]
    field_simp [ha0,hab.ne']

theorem al_cdf {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) (x:ℝ) :
    cdf (alLaw a b) x =
      if x≤0 then b/(a+b)*Real.exp (x/b) else 1-a/(a+b)*Real.exp (-x/a) := by
  rw [alLaw_density ha hb hab]
  have H := cdf_density (al_integrable ha hb hab) (alDensity_nonneg ha hb) (al_integral ha hb hab) x
  change cdf (densityMeasure (alDensity a b)) x = _ 
  rw [H]
  by_cases hx:x≤0
  · rw [ite_eq_left hx,al_left_mass ha hb hab hx]
  · rw [ite_eq_right hx]
    have H' := left_add_right_mass (al_integrable ha hb hab) x
    rw [al_right_mass ha hb hab (le_of_not_ge hx),al_integral ha hb hab] at H'
    linarith

theorem ModeDensity.al_reference_cdf (d:ModeDensity) (x:ℝ) :
    cdf (alLaw (d.q/d.M) (d.p/d.M)) x = d.G x := by
  have ha:0≤d.q/d.M:=div_nonneg d.q_nonneg d.M_pos.le
  have hb:0≤d.p/d.M:=div_nonneg d.p_nonneg d.M_pos.le
  have hsum : d.q/d.M+d.p/d.M=1/d.M := by rw [←add_div,add_comm,d.p_add_q]
  have hab:0<d.q/d.M+d.p/d.M := by rw [hsum]; exact one_div_pos.mpr d.M_pos
  rw [al_cdf ha hb hab,ModeDensity.G,hsum]
  by_cases hx:x≤0
  · rw [ite_eq_left hx,ite_eq_left hx]
    congr 1
    · field_simp [d.M_pos.ne']
    · congr 1
      by_cases hp:d.p=0
      · simp [hp]
      · field_simp [d.M_pos.ne',hp]
  · rw [ite_eq_right hx,ite_eq_right hx]
    congr 1
    congr 1
    · field_simp [d.M_pos.ne']
    · congr 1
      by_cases hq:d.q=0
      · simp [hq]
      · field_simp [d.M_pos.ne',hq]

theorem al_no_singletons {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) (x:ℝ) :
    alLaw a b {x}=0 := by
  rw [alLaw_density ha hb hab]
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton x)

end ReverseRogozin
#print axioms ReverseRogozin.ModeDensity.al_reference_cdf
