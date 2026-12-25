module

public import problems.fu_li_reverse_rogozin.lean.EndpointTail
public import problems.fu_li_reverse_rogozin.lean.DensityDomination

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

theorem kernel_center (g:ModeDensity) (M:ℝ) (μ:Measure ℝ) [IsProbabilityMeasure μ] (x:ℝ) :
    kernel g.f μ x-M=∫ y,(g.f (x-y)-M) ∂μ := by
  rw [integral_sub (kernel_integrable g.measurable g.bound μ x) (integrable_const _)]
  simp [kernel]

theorem kernel_le_mode (g:ModeDensity) (μ:Measure ℝ) [IsProbabilityMeasure μ] (x:ℝ) :
    kernel g.f μ x≤g.M := by
  unfold kernel
  have H := integral_mono (kernel_integrable g.measurable g.bound μ x) (integrable_const (c:=g.M)) (fun y=>g.mode (x-y))
  simpa using H

private theorem integral_substitution_reflect (f:ℝ→ℝ) (x:ℝ) :
    (∫ y,f (x-y))=∫ y,f y := by
  calc
    _ = ∫ y,(fun t=>f (x+t)) ((-1)*y) := by congr 1; funext y; congr 1; ring
    _ = _ := by rw [integral_comp_mul_left (fun t:ℝ=>f (x+t)) (-1),integral_add_left_eq_self]; norm_num

theorem kernel_al_centered (g:ModeDensity) (M:ℝ) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) (x:ℝ) :
    kernel g.f (alLaw a b) x-M=∫ y,alDensity a b (x-y)*(g.f y-M) := by
  let _ := al_probability a b
  rw [kernel_center,alLaw_density ha hb hab,
    integral_withDensity_eq_integral_toReal_smul (alDensity_measurable a b).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (alDensity_nonneg ha hb _),smul_eq_mul]
  calc
    _ = ∫ y,(fun z=>alDensity a b (x-z)*(g.f z-M)) (x-y) := by congr 1; funext y; simp only [sub_sub_cancel]
    _ = _ := integral_substitution_reflect (fun z:ℝ=>alDensity a b (x-z)*(g.f z-M)) x

theorem kernel_al_both (g:ModeDensity) {M a b:ℝ} (hM:0≤M) (ha:0<a) (hb:0<b) (x:ℝ) :
    (a+b)*(kernel g.f (alLaw a b) x-M)=Real.exp (-x/a)*past g M a x+Real.exp (x/b)*future g M b x := by
  let s := a+b
  have hs : 0<s := by dsimp [s]; positivity
  rw [kernel_al_centered g M ha.le hb.le (by positivity)]
  have he : (fun y=>alDensity a b (x-y)*(g.f y-M))=
      (fun y=>(Iic x).indicator (fun z=>Real.exp (-x/a)/s*leftSource g M a z) y+
        (Ioi x).indicator (fun z=>Real.exp (x/b)/s*rightSource g M b z) y) := by
    funext y
    by_cases h:y≤x
    · rw [indicator_of_mem h,indicator_of_notMem (show y∉Ioi x from not_lt.mpr h),add_zero]
      unfold alDensity leftSource
      rw [ite_eq_right ha.ne',ite_eq_right hb.ne',ite_eq_left (sub_nonneg.mpr h)]
      rw [show -(x-y)/a= -x/a+y/a by ring,Real.exp_add]; dsimp [s]; ring
    · rw [indicator_of_notMem h,indicator_of_mem (show y∈Ioi x from lt_of_not_ge h),zero_add]
      unfold alDensity rightSource
      rw [ite_eq_right ha.ne',ite_eq_right hb.ne',ite_eq_right (not_le.mpr (sub_neg.mpr (lt_of_not_ge h)))]
      rw [show (x-y)/b=x/b+(-y)/b by ring,Real.exp_add]
      dsimp [s]; ring
  rw [he,integral_add]
  · rw [integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi,integral_const_mul,integral_const_mul]
    change s*(Real.exp (-x/a)/s*past g M a x+Real.exp (x/b)/s*future g M b x)=_
    field_simp [hs.ne']
  · exact (integrable_indicator_iff measurableSet_Iic).mpr ((leftSource_integrable g hM ha x).const_mul _)
  · exact (integrable_indicator_iff measurableSet_Ioi).mpr ((rightSource_integrable g hM hb x).const_mul _)

theorem alLaw_left (s:ℝ) : alLaw s 0=signedGammaLaw 0 s := by
  let _ := signedGammaLaw_probability 0 s
  unfold alLaw; rw [neg_zero,signedGamma_zero,conv_dirac_zero]
theorem alLaw_right (s:ℝ) : alLaw 0 s=signedGammaLaw 0 (-s) := by
  let _ := signedGammaLaw_probability 0 (-s)
  unfold alLaw; rw [signedGamma_zero,dirac_zero_conv]

theorem kernel_al_left (g:ModeDensity) (M:ℝ) {s:ℝ} (hs:0<s) (x:ℝ) :
    s*(kernel g.f (alLaw s 0) x-M)=Real.exp (-x/s)*past g M s x := by
  rw [kernel_al_centered g M hs.le le_rfl (by simpa using hs)]
  have he : (fun y=>alDensity s 0 (x-y)*(g.f y-M))=
      (Iic x).indicator (fun z=>Real.exp (-x/s)/s*leftSource g M s z) := by
    funext y
    unfold alDensity leftSource
    rw [ite_eq_right hs.ne',ite_eq_left rfl,signedGamma_zero_pos hs]
    by_cases h:y≤x
    · rw [indicator_of_mem h,ite_eq_left (sub_nonneg.mpr h),show -(x-y)/s= -x/s+y/s by ring,Real.exp_add]
      ring
    · rw [indicator_of_notMem h,ite_eq_right (not_le.mpr (sub_neg.mpr (lt_of_not_ge h))),zero_mul]
  rw [he,integral_indicator measurableSet_Iic,integral_const_mul]
  change s*(Real.exp (-x/s)/s*past g M s x)=_
  field_simp [hs.ne']

theorem kernel_al_right (g:ModeDensity) (M:ℝ) {s:ℝ} (hs:0<s) (x:ℝ) :
    s*(kernel g.f (alLaw 0 s) x-M)=Real.exp (x/s)*future g M s x := by
  rw [kernel_al_centered g M le_rfl hs.le (by simpa using hs)]
  have he : (fun y=>alDensity 0 s (x-y)*(g.f y-M))=
      (Ici x).indicator (fun z=>Real.exp (x/s)/s*rightSource g M s z) := by
    funext y
    unfold alDensity rightSource
    rw [ite_eq_left rfl,signedGamma_zero_neg hs]
    by_cases h:x≤y
    · rw [indicator_of_mem h,ite_eq_left (sub_nonpos.mpr h),show (x-y)/s=x/s+(-y)/s by ring,Real.exp_add]
      ring
    · rw [indicator_of_notMem h,ite_eq_right (not_le.mpr (sub_pos.mpr (lt_of_not_ge h))),zero_mul]
  rw [he,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul]
  change s*(Real.exp (x/s)/s*future g M s x)=_
  field_simp [hs.ne']

theorem al_kernel_domination_iff (g:ModeDensity) {a b C:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) (hC:0≤C) :
    densityMeasure g.f ∗ alLaw a b≤ENNReal.ofReal C • volume ↔ ∀ x,kernel g.f (alLaw a b) x≤C := by
  let e := alModeDensity ha hb hab
  have he : densityMeasure e.f=alLaw a b := (alLaw_density ha hb hab).symm
  have h := g.conv_measure e
  rw [he] at h
  rw [← h]
  constructor
  · intro hdom x
    have H := density_domination_continuous hC (g.conv_cont e) hdom x
    change (g.conv e).f x≤C at H
    rw [g.conv_kernel e,he] at H
    exact H
  · intro H
    apply density_domination_of_bound
    intro x; rw [g.conv_kernel e,he]; exact H x

#print axioms kernel_al_both
#print axioms kernel_al_left
#print axioms kernel_al_right
#print axioms al_kernel_domination_iff
end ReverseRogozin.Heterogeneous
