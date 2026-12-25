module

public import problems.fu_li_reverse_rogozin.lean.GammaPeak
public import Mathlib.Analysis.LConvolution

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Real
open scoped ENNReal MeasureTheory

theorem gamma_convolution_step (m : ℕ) (x : ℝ) :
    (∫ y, gamma m y * gamma 0 (x-y)) = gamma (m+1) x := by
  by_cases hx:0≤x
  · have H : (fun y=>gamma m y*gamma 0 (x-y)) =
        (Icc 0 x).indicator (fun y=>Real.exp (-x)/(m.factorial:ℝ)*y^m) := by
      funext y
      by_cases hy:0≤y <;> by_cases hyx:y≤x
      · rw [gamma,ite_eq_left hy,gamma,ite_eq_left (sub_nonneg.mpr hyx),
            indicator_of_mem (show y∈Icc 0 x from ⟨hy,hyx⟩)]
        simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,div_one]
        rw [show -(x-y)=-x+y by ring,Real.exp_add]
        have he : Real.exp (-y)*Real.exp y=1 := by rw [←Real.exp_add]; simp
        calc
          y^m*Real.exp (-y)/(m.factorial:ℝ)*(Real.exp (-x)*Real.exp y)
            = Real.exp (-x)/(m.factorial:ℝ)*y^m*(Real.exp (-y)*Real.exp y) := by ring
          _ = _ := by rw [he,mul_one]
      · simp [gamma,hy,hyx,show ¬0≤x-y from by linarith]
      · simp [gamma,hy]
      · simp [gamma,hy]
    rw [H,integral_indicator measurableSet_Icc,integral_const_mul,
        integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hx]
    rw [integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m),sub_zero,gamma,ite_eq_left hx,Nat.factorial_succ,Nat.cast_mul]
    push_cast
    have hm : (m:ℝ)+1≠0 := by positivity
    field_simp [hm]
  · have H (y:ℝ) : gamma m y*gamma 0 (x-y)=0 := by
      by_cases hy:0≤y
      · simp [gamma,hy,show ¬0≤x-y from by linarith]
      · simp [gamma,hy]
    simp_rw [H]; simp [gamma,hx]

theorem gamma_convolution_integrable (m : ℕ) (x : ℝ) :
    Integrable (fun y=>gamma m y * gamma 0 (x-y)) volume := by
  refine ((gamma_integrable m).const_mul (gammaPeak 0)).mono' (by fun_prop)
    (ae_of_all _ fun y=> ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (gamma_mode 0 (x-y)) (gamma_nonneg _ _)
    |>.trans_eq (mul_comm _ _)

def gammaLaw (m:ℕ) : Measure ℝ := volume.withDensity (fun x=>ENNReal.ofReal (gamma m x))

theorem gammaLaw_probability (m:ℕ) : IsProbabilityMeasure (gammaLaw m) := by
  constructor
  unfold gammaLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
    (gamma_integrable m),gamma_integral,ENNReal.ofReal_one]
  exact ae_of_all _ (gamma_nonneg m)

/-- The next sum of independent exponentials has exactly the next gamma law. -/
theorem gammaLaw_convolution_step (m:ℕ) :
    gammaLaw m ∗ gammaLaw 0 = gammaLaw (m+1) := by
  unfold gammaLaw
  rw [conv_withDensity_eq_lconvolution (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [lconvolution_def]
  simp_rw [←sub_eq_neg_add,←ENNReal.ofReal_mul (gamma_nonneg m _)]
  rw [←ofReal_integral_eq_lintegral_ofReal (gamma_convolution_integrable m x)
    (ae_of_all _ fun y=>mul_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)),gamma_convolution_step]

end ReverseRogozin
#print axioms ReverseRogozin.gammaLaw_convolution_step
