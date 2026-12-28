module
public import problems.avkhadiev_hardy_problem8.lean.HardyMovingBall
public import problems.avkhadiev_hardy_problem8.lean.HardyQHPath
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology intervalIntegral
open scoped NNReal ContDiff
namespace HardyMovingPath
noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The actual fixed-ball average is Lipschitz along a Lipschitz curve; this
justifies absolute continuity and the FTC for the average, without an a.e.
spatial derivative argument along the curve. -/
theorem movingAverage_lipschitz (d : E3 → ℝ) (hd : LipschitzWith 1 d)
    (u : E3 → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u)
    (α : ℝ) (ha : 0 ≤ α) (γ : ℝ → E3) (Cg : ℝ≥0) (hγlip : LipschitzWith Cg γ) :
    LipschitzWith (Real.toNNReal ((Cu:ℝ)*(1+α)*(Cg:ℝ)))
      (HardyMovingAverage.movingAverage (HardyMovingAverage.unitBallProbability volume) d u α γ) := by
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let : IsProbabilityMeasure ν := HardyMovingAverage.unitBallProbability_isProbability volume
  have hν := HardyMovingAverage.unitBallProbability_ae_norm (volume : Measure E3)
  let Y := fun t ξ => HardyMovingAverage.moving d α γ t ξ
  have hcont (t : ℝ) : Continuous (fun ξ => u (Y t ξ)) := by
    apply hulip.continuous.comp
    unfold Y HardyMovingAverage.moving
    fun_prop
  have hint (t : ℝ) := HardyMovingBall.unitBallProbability_integrable_continuous (volume : Measure E3) (fun ξ => u (Y t ξ)) (hcont t)
  apply LipschitzWith.of_dist_le'
  intro t s
  rw [Real.dist_eq]
  change |(∫ ξ, u (Y t ξ) ∂ν) - (∫ ξ, u (Y s ξ) ∂ν)| ≤ _
  rw [← integral_sub (hint t) (hint s)]
  apply (MeasureTheory.abs_integral_le_integral_abs).trans
  have hpt : ∀ᵐ ξ ∂ν, |u (Y t ξ)-u (Y s ξ)| ≤ (Cu:ℝ)*(1+α)*(Cg:ℝ)*dist t s := by
    filter_upwards [hν] with ξ hξ
    have hb := (hulip.comp (HardyMovingAverage.moving_lipschitz d hd α ha γ Cg hγlip ξ hξ)).dist_le_mul t s
    simp only [Function.comp_def, NNReal.coe_mul, Real.coe_toNNReal _ (show 0 ≤ (1+α)*(Cg:ℝ) by positivity), Real.dist_eq] at hb
    convert hb using 1
    rw [Real.dist_eq]
    ring
  have hh := integral_mono_ae ((hint t).sub (hint s)).abs
      (integrable_const ((Cu:ℝ)*(1+α)*(Cg:ℝ)*dist t s)) hpt
  simpa using hh

/-- Actual integrated path estimate under the explicit geometric inclusion
of all relative balls in a common measurable region. The integration uses
Rademacher and the AC FTC for a globally Lipschitz polygonal curve (or any
such Lipschitz curve). `s` is a positive lower bound for anchor clearance.
The constant inside the p-root is independent of p. -/
theorem moving_path_bound (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ ∞ u)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (γ : ℝ → E3) (Cg : ℝ≥0) (hγlip : LipschitzWith Cg γ)
    (a b L s : ℝ) (hab : a ≤ b) (_hL : 0 ≤ L) (hs : 0 < s)
    (havoid : ∀ t ∈ Icc a b, γ t ∉ F) (hsd : s ≤ Metric.infDist (γ a) F)
    (hlength : HardyQHPath.qhLength (fun t => Metric.infDist (γ t) F)
      (fun t => ‖deriv γ t‖) a b ≤ L)
    (B : Set E3) (_hB : MeasurableSet B)
    (hballs : ∀ t ∈ Icc a b, closedBall (γ t) (α*Metric.infDist (γ t) F) ⊆ B)
    (p : ℝ) (hp : 1 ≤ p)
    (hint : IntegrableOn (fun z => (Metric.infDist z F)^(-2:ℝ) *
      (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p) B) :
    |HardyMovingAverage.movingAverage (HardyMovingAverage.unitBallProbability volume)
      (fun z => Metric.infDist z F) u α γ b - HardyMovingAverage.movingAverage
      (HardyMovingAverage.unitBallProbability volume) (fun z => Metric.infDist z F) u α γ a| ≤
      ((1+α)/(1-α)) * L * ((HardyMovingBall.localConstant α*Real.exp L/s) *
        ∫ z in B, (Metric.infDist z F)^(-2:ℝ) *
          (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p)^(1/p) := by
  let d := fun z : E3 => Metric.infDist z F
  let G := HardyMovingAverage.kernel d u
  let W := fun z => (d z)^(-2:ℝ) * (G z)^p
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let avg := HardyMovingAverage.movingAverage ν d u α γ
  let A := (1+α)/(1-α)
  let C := HardyMovingBall.localConstant α*Real.exp L/s
  let M := ∫ z in B, W z
  let speed := fun t => ‖deriv γ t‖
  let density := HardyQHPath.qhDensity (fun t => d (γ t)) speed
  have hdlip : LipschitzWith 1 d := Metric.lipschitz_infDist_pt F
  have hγAC : AbsolutelyContinuousOnInterval γ a b := hγlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hγdiff : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ γ t := hγlip.ae_differentiableAt (μ := (volume : Measure ℝ))
  have hdγdiff : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ (fun t => d (γ t)) t :=
    (hdlip.comp hγlip).ae_differentiableAt_of_real (μ := (volume : Measure ℝ))
  have hspeed : IntervalIntegrable speed volume a b := by
    apply (intervalIntegrable_const (c := (Cg:ℝ))).mono_fun'
    · exact (measurable_deriv γ).norm.aestronglyMeasurable
    · filter_upwards with t
      simpa only [speed, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        (norm_deriv_le_of_lipschitz (x₀ := t) hγlip)
  have hdpos : ∀ t ∈ Icc a b, 0 < d (γ t) := fun t ht => (hF.notMem_iff_infDist_pos hne).mp (havoid t ht)
  have hdAC := (hdlip.comp_absolutelyContinuousOnInterval hγAC)
  have hdenInt : IntervalIntegrable density volume a b := by
    apply HardyQHPath.qh_density_integrable hdAC _ hspeed
    simpa [uIcc_of_le hab] using hdpos
  have hdlow : ∀ t ∈ Icc a b, s*Real.exp (-L) ≤ d (γ t) := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl ht.2
    have hsub' : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hdiffAt : ∀ᵐ z ∂volume.restrict (Icc a t), DifferentiableAt ℝ γ z := ae_restrict_of_ae hγdiff
    have hq := HardyQHPath.qh_curve_endpoint_bounds d hdlip γ ht.1 (hγAC.mono hsub) hdiffAt
      (hspeed.mono_set hsub) (fun z hz => hdpos z (hsub' hz))
    have hkt : HardyQHPath.qhLength (fun t => d (γ t)) speed a t ≤ L := by
      apply le_trans _ hlength
      unfold HardyQHPath.qhLength
      exact integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ (fun z => by
        unfold HardyQHPath.qhDensity speed d
        exact div_nonneg (norm_nonneg _) Metric.infDist_nonneg)) hdenInt
    exact (mul_le_mul hsd (Real.exp_le_exp.mpr (neg_le_neg hkt)) (Real.exp_pos _).le (hs.trans_le hsd).le).trans hq.1
  have hA : 0 ≤ A := (HardyMovingAverage.factor_pos α ha.le ha').le
  have hlocalC : 0 ≤ HardyMovingBall.localConstant α := by
    unfold HardyMovingBall.localConstant
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW0 : ∀ z, 0 ≤ W z := fun z => mul_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _)
    (Real.rpow_nonneg (mul_nonneg Metric.infDist_nonneg (norm_nonneg _)) _)
  have hM : 0 ≤ M := integral_nonneg_of_ae (ae_of_all _ hW0)
  have hroot : 0 ≤ (C*M)^(1/p) := Real.rpow_nonneg (mul_nonneg hC hM) _
  have havgAC : AbsolutelyContinuousOnInterval avg a b :=
    (movingAverage_lipschitz d hdlip u Cu hulip α ha.le γ Cg hγlip).lipschitzOnWith.absolutelyContinuousOnInterval
  have hbound : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv avg t| ≤ (A*(C*M)^(1/p))*density t := by
    filter_upwards [ae_restrict_of_ae hγdiff, ae_restrict_of_ae hdγdiff, ae_restrict_mem measurableSet_Icc] with t ht ht' htab
    have hloc := HardyMovingBall.moving_average_local_bound F hF hne u Cu hulip hu α ha ha' γ Cg hγlip
      t (deriv (fun t => d (γ t)) t) (deriv γ t) ht.hasDerivAt ht'.hasDerivAt (havoid t htab) p hp
    let Bt := closedBall (γ t) (α*d (γ t))
    have hBint : (∫ z in Bt, W z) ≤ M := by
      exact setIntegral_mono_set hint (ae_of_all _ hW0) (ae_of_all _ (hballs t htab))
    have hBt0 : 0 ≤ ∫ z in Bt, W z := integral_nonneg_of_ae (ae_of_all _ hW0)
    have hd' := hdpos t htab
    have hcoef : HardyMovingBall.localConstant α/d (γ t) ≤ C := by
      dsimp [C]
      rw [div_le_div_iff₀ hd' hs]
      have hlo := mul_le_mul_of_nonneg_right (hdlow t htab) (Real.exp_pos L).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hlo
      nlinarith only [mul_le_mul_of_nonneg_left hlo hlocalC]
    have hprod := mul_le_mul hcoef hBint hBt0 hC
    have hsqrt := Real.rpow_le_rpow (mul_nonneg (div_nonneg hlocalC hd'.le) hBt0) hprod (by positivity : 0 ≤ 1/p)
    have hsharp : d (γ t)*|deriv avg t| ≤ A*speed t*(C*M)^(1/p) :=
      hloc.trans (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hA (norm_nonneg _)))
    unfold density HardyQHPath.qhDensity
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd').2
    nlinarith only [hsharp]
  change |avg b-avg a| ≤ A*L*(C*M)^(1/p)
  rw [← havgAC.integral_deriv_eq_sub]
  calc
    _ ≤ ∫ t in a..b, |deriv avg t| := abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, (A*(C*M)^(1/p))*density t :=
      integral_mono_ae_restrict hab havgAC.intervalIntegrable_deriv.abs (hdenInt.const_mul _) hbound
    _ = (A*(C*M)^(1/p))*(∫ t in a..b, density t) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ (A*(C*M)^(1/p))*L := mul_le_mul_of_nonneg_left hlength (mul_nonneg hA hroot)
    _ = _ := by ring

#print axioms movingAverage_lipschitz
#print axioms moving_path_bound
end
end HardyMovingPath

end AvkhadievHardyProblem8
