module
public import problems.avkhadiev_hardy_problem8.lean.HardySmoothingError
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathComplete
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open MeasureTheory MeasureTheory.Measure Metric Set Module
open scoped NNReal ENNReal Topology ContDiff
namespace HardySmoothingNorm
noncomputable section

open HardySmoothingError
abbrev E3 := HardySmoothingError.E3

def weightedMeasure (F : Set E3) : Measure E3 :=
  (volume.restrict Fᶜ).withDensity (fun x => ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ)))

def alpha : ℝ := 2^(-32:ℤ)

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity
theorem alpha_lt_one : alpha < 1 := by norm_num [alpha]

theorem alpha_coefficient (p : ℝ) (hp : 1 ≤ p) :
    ENNReal.ofReal ((alpha/(1-alpha))^p) *
      (ENNReal.ofReal ((1+alpha)^2) * ((Real.toNNReal (1/(1-alpha)):ℝ≥0):ℝ≥0∞)^3) ≤ 1 := by
  let c := alpha/(1-alpha)
  let C := (1+alpha)^2/(1-alpha)^3
  have hc : 0 ≤ c := by unfold c; exact div_nonneg alpha_pos.le (sub_pos.mpr alpha_lt_one).le
  have hc1 : c ≤ 1 := by norm_num [c,alpha]
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (pow_nonneg (sub_pos.mpr alpha_lt_one).le _)
  have hprod : c*C ≤ 1 := by norm_num [c,C,alpha]
  have hpw := Real.rpow_le_self_of_le_one hc hc1 hp
  have hreal : c^p*C ≤ 1 := (mul_le_mul_of_nonneg_right hpw hC).trans hprod
  have he : ((Real.toNNReal (1/(1-alpha)):ℝ≥0):ℝ≥0∞) =
      ENNReal.ofReal (1/(1-alpha)) := rfl
  rw [he, ← ENNReal.ofReal_pow (div_nonneg zero_le_one (sub_pos.mpr alpha_lt_one).le),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  have heq : (1+alpha)^2*(1/(1-alpha))^3 = C := by
    unfold C
    field_simp
  rw [heq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc _), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Complete actual weighted norm smoothing error, in the same norm form
as the global cell/path assembly. No finiteness assumption is needed. -/
theorem smoothing_eLpNorm (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun x => u x-smoothed F alpha u x) (ENNReal.ofReal p) (weightedMeasure F) ≤
      eLpNorm (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u)
        (ENNReal.ofReal p) (weightedMeasure F) := by
  let G := HardyMovingAverage.kernel (fun z => Metric.infDist z F) u
  let v := fun x => u x-smoothed F alpha u x
  let μ := volume.restrict Fᶜ
  let W := fun x : E3 => ENNReal.ofReal ((Metric.infDist x F)^(-2:ℝ))
  have hG0 (x : E3) : 0 ≤ G x := mul_nonneg Metric.infDist_nonneg (norm_nonneg _)
  have hG : Measurable G :=
    (Metric.continuous_infDist_pt F).measurable.mul (hu.continuous_fderiv (by simp)).norm.measurable
  have hv : Measurable v := hu.continuous.measurable.sub (smoothed_measurable F alpha u hu.continuous)
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp ((Metric.continuous_infDist_pt F).measurable.pow_const _)
  have hp0 : 0 < p := by linarith
  change eLpNorm v _ (μ.withDensity W) ≤ eLpNorm G _ (μ.withDensity W)
  rw [HardyGlobalPathNorm.eLpNorm_real_eq v hv p hp0, HardyGlobalPathNorm.eLpNorm_real_eq G hG p hp0]
  have hvp : Measurable (fun x => (ENNReal.ofReal |v x|)^p) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hv)).pow_const _
  have hGp : Measurable (fun x => (ENNReal.ofReal |G x|)^p) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hG)).pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul μ hW hvp, lintegral_withDensity_eq_lintegral_mul μ hW hGp]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have hh := smoothing_error_lintegral F hF hne alpha alpha_pos.le alpha_lt_one u hu p hp
  have hE : (∫⁻ x, (W * (fun x => (ENNReal.ofReal |v x|)^p)) x ∂μ) ≤
      (ENNReal.ofReal ((alpha/(1-alpha))^p) *
        (ENNReal.ofReal ((1+alpha)^2) * ((Real.toNNReal (1/(1-alpha)):ℝ≥0):ℝ≥0∞)^3)) *
          ∫⁻ x, (W * (fun x => (ENNReal.ofReal |G x|)^p)) x ∂μ := by
    simpa only [W,v,smoothed,G,Pi.mul_apply,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      abs_of_nonneg (hG0 _),ENNReal.ofReal_rpow_of_nonneg (hG0 _) hp0.le] using hh
  exact hE.trans (by simpa only [one_mul] using mul_le_mul_left (alpha_coefficient p hp) _)

end
end HardySmoothingNorm
#print axioms HardySmoothingNorm.alpha_pos
#print axioms HardySmoothingNorm.alpha_lt_one
#print axioms HardySmoothingNorm.alpha_coefficient
#print axioms HardySmoothingNorm.smoothing_eLpNorm

end AvkhadievHardyProblem8
