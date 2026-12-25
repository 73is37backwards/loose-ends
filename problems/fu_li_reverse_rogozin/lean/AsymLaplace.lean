module

public import problems.fu_li_reverse_rogozin.lean.GammaSplit

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal MeasureTheory

def alLaw (a b : ℝ) : Measure ℝ := signedGammaLaw 0 a ∗ signedGammaLaw 0 (-b)

def alDensity (a b x : ℝ) : ℝ :=
  if a=0 then signedGamma 0 (-b) x
  else if b=0 then signedGamma 0 a x
  else if 0≤x then Real.exp (-x/a)/(a+b) else Real.exp (x/b)/(a+b)

theorem signedGamma_zero (m:ℕ) : signedGammaLaw m 0 = Measure.dirac 0 := by
  let _ := gammaLaw_probability m
  unfold signedGammaLaw
  simp

theorem al_probability (a b:ℝ) : IsProbabilityMeasure (alLaw a b) := by
  let _ := signedGammaLaw_probability 0 a
  let _ := signedGammaLaw_probability 0 (-b)
  unfold alLaw
  infer_instance

theorem alDensity_measurable (a b:ℝ) : Measurable (alDensity a b) := by
  unfold alDensity
  split_ifs
  · exact signedGamma_measurable 0 _
  · exact signedGamma_measurable 0 _
  · exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

theorem alDensity_nonneg {a b:ℝ} (ha:0≤a) (hb:0≤b) (x:ℝ) : 0≤alDensity a b x := by
  unfold alDensity
  split_ifs <;> first | exact signedGamma_nonneg _ _ _ | positivity

theorem al_exp_kernel {a b:ℝ} (ha:0<a) (hb:0<b) (x:ℝ) :
    kernel (signedGamma 0 a) (signedGammaLaw 0 (-b)) x =
      if 0≤x then Real.exp (-x/a)/(a+b) else Real.exp (x/b)/(a+b) := by
  unfold kernel
  rw [signedGammaLaw_density 0 (neg_ne_zero.mpr hb.ne'),
    integral_withDensity_eq_integral_toReal_smul ((signedGamma_measurable 0 (-b)).ennreal_ofReal)
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (signedGamma_nonneg _ _ _),smul_eq_mul]
  let d:ℝ:=a⁻¹+b⁻¹
  have hd:0<d:=by dsimp [d]; positivity
  have HE : (fun y=>signedGamma 0 (-b) y * signedGamma 0 a (x-y)) =
      (Iic (min 0 x)).indicator (fun y=>(Real.exp (-x/a)/(a*b))*Real.exp (d*y)) := by
    funext y
    have H1 : 0≤y/(-b) ↔ y≤0 := by
      rw [div_nonneg_iff]
      constructor
      · rintro (⟨_,h⟩|⟨h,_⟩); linarith; exact h
      · intro h; exact Or.inr ⟨h,by linarith⟩
    have H2 : 0≤(x-y)/a ↔ y≤x := by
      rw [div_nonneg_iff]
      constructor
      · rintro (⟨h,_⟩|⟨_,h⟩); linarith; linarith
      · intro h; exact Or.inl ⟨sub_nonneg.mpr h,ha.le⟩
    unfold signedGamma gamma
    rw [abs_of_pos ha,abs_neg,abs_of_pos hb]
    by_cases h : y∈Iic (min 0 x)
    · have h' : y≤0 ∧ y≤x := le_min_iff.mp h
      rw [ite_eq_left (H1.mpr h'.1),ite_eq_left (H2.mpr h'.2),indicator_of_mem h]
      simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,div_one]
      rw [div_mul_div_comm,←Real.exp_add]
      rw [show -(y/(-b)) + -((x-y)/a)= -x/a+d*y by dsimp [d]; field_simp [ha.ne',hb.ne']; ring]
      rw [Real.exp_add]; ring
    · rw [indicator_of_notMem h]
      by_cases hy:y≤0
      · have hyx : ¬ y≤x := fun hh=>h (le_min hy hh)
        rw [ite_eq_right (not_congr H2 |>.mpr hyx)]
        simp
      · rw [ite_eq_right (not_congr H1 |>.mpr hy)]
        simp
  rw [HE,integral_indicator measurableSet_Iic,integral_const_mul,integral_exp_mul_Iic hd]
  have hD : a*b*d=a+b := by dsimp [d]; field_simp [ha.ne',hb.ne']; ring
  by_cases hx:0≤x
  · rw [ite_eq_left hx,min_eq_left hx,mul_zero,Real.exp_zero,div_mul_div_comm,hD,mul_one]
  · rw [ite_eq_right hx,min_eq_right (le_of_not_ge hx),div_mul_div_comm,hD,←Real.exp_add]
    congr 2
    dsimp [d]
    field_simp [ha.ne',hb.ne']; ring

/-- A convolution of nonnegative bounded integrable densities is the exact
conditional kernel, as a law, not merely a pointwise proposed formula. -/
theorem density_conv_kernel (f g:ℝ→ℝ) (hf:Measurable f) (hg:Measurable g)
    (fn:∀x,0≤f x) (gn:∀x,0≤g x) (gi:Integrable g)
    {B:ℝ} (hB:∀x, f x≤B) :
    (volume.withDensity (fun x=>ENNReal.ofReal (g x))) ∗
      (volume.withDensity (fun x=>ENNReal.ofReal (f x))) =
      volume.withDensity (fun x=>ENNReal.ofReal (kernel f (volume.withDensity (fun y=>ENNReal.ofReal (g y))) x)) := by
  rw [conv_withDensity_eq_lconvolution (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [lconvolution_def,kernel,integral_withDensity_eq_integral_toReal_smul (by fun_prop : Measurable (fun y=>ENNReal.ofReal (g y))) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [←sub_eq_neg_add,←ENNReal.ofReal_mul (gn _),ENNReal.toReal_ofReal (gn _),smul_eq_mul]
  have hi : Integrable (fun y=>g y*f (x-y)) :=
    (gi.const_mul B).mono' (by fun_prop) (ae_of_all _ fun y=>by
      rw [Real.norm_of_nonneg (mul_nonneg (gn _) (fn _))]
      exact (mul_le_mul_of_nonneg_left (hB _) (gn _)).trans_eq (mul_comm _ _))
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y=>mul_nonneg (gn _) (fn _))]

theorem alLaw_density {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) :
    alLaw a b=volume.withDensity (fun x=>ENNReal.ofReal (alDensity a b x)) := by
  by_cases hA:a=0
  · subst a
    have b0:0<b := by linarith
    unfold alLaw alDensity
    simp only [ite_true,signedGamma_zero,dirac_zero_conv,signedGammaLaw_density 0 (neg_ne_zero.mpr b0.ne')]
  · by_cases hB:b=0
    · subst b
      unfold alLaw alDensity
      simp only [ite_eq_right hA,ite_true,neg_zero,signedGamma_zero,conv_dirac_zero,signedGammaLaw_density 0 hA]
    · have ha' := lt_of_le_of_ne ha (Ne.symm hA)
      have hb' := lt_of_le_of_ne hb (Ne.symm hB)
      unfold alLaw
      let _ := signedGammaLaw_probability 0 a
      let _ := signedGammaLaw_probability 0 (-b)
      rw [conv_comm,signedGammaLaw_density 0 (neg_ne_zero.mpr hB),signedGammaLaw_density 0 hA,
        density_conv_kernel _ _ (signedGamma_measurable 0 a) (signedGamma_measurable 0 (-b))
          (signedGamma_nonneg _ _) (signedGamma_nonneg _ _) (signedGamma_integrable _ (neg_ne_zero.mpr hB))
          (signedGamma_bound _ a)]
      congr 1
      funext x
      rw [←signedGammaLaw_density 0 (neg_ne_zero.mpr hB),al_exp_kernel ha' hb']
      simp [alDensity,hA,hB]

def splitGammaLaw (m:ℕ) (a b:ℝ) : Measure ℝ := signedGammaLaw m a ∗ signedGammaLaw m (-b)

theorem splitGamma_probability (m:ℕ) (a b:ℝ) : IsProbabilityMeasure (splitGammaLaw m a b) := by
  let _ := signedGammaLaw_probability m a
  let _ := signedGammaLaw_probability m (-b)
  unfold splitGammaLaw; infer_instance

theorem splitGamma_convolution_step (m:ℕ) (a b:ℝ) :
    splitGammaLaw m a b ∗ alLaw a b = splitGammaLaw (m+1) a b := by
  let _ := signedGammaLaw_probability m a
  let _ := signedGammaLaw_probability m (-b)
  let _ := signedGammaLaw_probability 0 a
  let _ := signedGammaLaw_probability 0 (-b)
  unfold splitGammaLaw alLaw
  rw [←signedGammaLaw_convolution_step m a,←signedGammaLaw_convolution_step m (-b)]
  rw [conv_assoc,←conv_assoc (signedGammaLaw m (-b)),conv_comm (signedGammaLaw m (-b)) (signedGammaLaw 0 a),
    conv_assoc,←conv_assoc]

end ReverseRogozin
#print axioms ReverseRogozin.alLaw_density
#print axioms ReverseRogozin.splitGamma_convolution_step
