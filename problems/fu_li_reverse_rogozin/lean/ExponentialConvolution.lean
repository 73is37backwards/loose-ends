module

public import problems.fu_li_reverse_rogozin.lean.ExponentialGroups

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- The probability density of a positive exponential of scale `a`. -/
def positiveExpMode (a:ℝ) (ha:0<a) : ModeDensity := alModeDensity (a:=a) (b:=0) ha.le le_rfl (by simpa using ha)

lemma positiveExpMode_f (a:ℝ) (ha:0<a) (x:ℝ) :
    (positiveExpMode a ha).f x=if 0≤x then (1/a)*Real.exp (-x/a) else 0 := by
  change alDensity a 0 x=_
  simp [alDensity,ha.ne',signedGamma_zero_pos ha]

lemma positiveExpMode_law (a:ℝ) (ha:0<a) : densityMeasure (positiveExpMode a ha).f=signedGammaLaw 0 a := by
  change densityMeasure (alDensity a 0)=_
  unfold densityMeasure
  rw [← alLaw_density ha.le (by norm_num) (by simpa using ha),alLaw]
  have := signedGammaLaw_probability 0 a
  rw [neg_zero,signedGamma_zero,conv_dirac_zero]

/-- Exact ordinary-integral formula for convolving a nonnegative-support
    density with a positive exponential. This is the standard recursive
    hypoexponential density formula, checked including its endpoint x=0. -/
theorem positiveExp_conv_formula (a:ℝ) (ha:0<a) (d:ModeDensity)
    (hsupp:∀ y<0,d.f y=0) (x:ℝ) :
    ((positiveExpMode a ha).conv d).f x = if 0≤x then
      (1/a)*Real.exp (-x/a)*(∫ t in 0..x, Real.exp (t/a)*d.f t) else 0 := by
  simp only [ModeDensity.conv_f,convFun]
  by_cases hx:0≤x
  · rw [ite_eq_left hx]
    have he : (fun y=>(positiveExpMode a ha).f (x-y)*d.f y)=
      (Icc 0 x).indicator (fun y=>(1/a)*Real.exp (-x/a)*(Real.exp (y/a)*d.f y)) := by
      funext y
      by_cases hy:y∈Icc 0 x
      · rw [indicator_of_mem hy,positiveExpMode_f,ite_eq_left (sub_nonneg.mpr hy.2)]
        rw [show -(x-y)/a=(-x/a)+(y/a) by ring,Real.exp_add];ring
      · rw [indicator_of_notMem hy]
        by_cases hy0:0≤y
        · have hxy:x<y:=lt_of_not_ge (fun H=>hy ⟨hy0,H⟩)
          rw [positiveExpMode_f,ite_eq_right (by linarith),zero_mul]
        · rw [hsupp y (lt_of_not_ge hy0),mul_zero]
    rw [he,integral_indicator measurableSet_Icc,integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hx]
  · rw [ite_eq_right hx]
    have hzero (y:ℝ):(positiveExpMode a ha).f (x-y)*d.f y=0 :=by
      by_cases hy:0≤y
      · rw [positiveExpMode_f,ite_eq_right (by linarith),zero_mul]
      · rw [hsupp y (lt_of_not_ge hy),mul_zero]
    simp [hzero]

end ReverseRogozin
#print axioms ReverseRogozin.positiveExp_conv_formula
