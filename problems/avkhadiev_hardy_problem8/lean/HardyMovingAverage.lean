module
public import problems.avkhadiev_hardy_problem8.lean.HardyQHPath
public import problems.avkhadiev_hardy_problem8.lean.HardyLpBridge
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff
namespace HardyMovingAverage
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def moving (d : V → ℝ) (α : ℝ) (γ : ℝ → V) (t : ℝ) (ξ : V) : V :=
  γ t + (α*d (γ t)) • ξ

def movingDerivative (α dh : ℝ) (v ξ : V) : V := v + (α*dh) • ξ

def kernel (d : V → ℝ) (u : V → ℝ) (y : V) : ℝ := d y * ‖fderiv ℝ u y‖

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem factor_pos (α : ℝ) (ha : 0 ≤ α) (ha' : α < 1) : 0 < (1+α)/(1-α) :=
  div_pos (by linarith) (by linarith)

theorem moving_hasDerivAt (d : V → ℝ) (α : ℝ) (γ : ℝ → V) (t dh : ℝ) (v ξ : V)
    (hγ : HasDerivAt γ v t) (hd : HasDerivAt (fun s => d (γ s)) dh t) :
    HasDerivAt (fun s => moving d α γ s ξ) (movingDerivative α dh v ξ) t := by
  exact hγ.add ((hd.const_mul α).smul_const ξ)

theorem moving_speed_bound (α dh : ℝ) (v ξ : V) (ha : 0 ≤ α)
    (hξ : ‖ξ‖ ≤ 1) (hd : |dh| ≤ ‖v‖) :
    ‖movingDerivative α dh v ξ‖ ≤ (1+α)*‖v‖ := by
  unfold movingDerivative
  calc
    ‖v + (α*dh) • ξ‖ ≤ ‖v‖ + ‖(α*dh) • ξ‖ := norm_add_le _ _
    _ = ‖v‖ + α * |dh| * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    _ ≤ ‖v‖ + α*‖v‖ := by
      apply add_le_add_right _ _
      calc
        α * |dh| * ‖ξ‖ ≤ α * |dh| * 1 := mul_le_mul_of_nonneg_left hξ (mul_nonneg ha (abs_nonneg _))
        _ = α * |dh| := mul_one _
        _ ≤ α*‖v‖ := mul_le_mul_of_nonneg_left hd ha
    _ = _ := by ring

/-- The actual moving point stays in the relative-radius ball. -/
theorem moving_dist_bound (d : V → ℝ) (α : ℝ) (γ : ℝ → V) (t : ℝ) (ξ : V)
    (ha : 0 ≤ α) (hd : 0 ≤ d (γ t)) (hξ : ‖ξ‖ ≤ 1) :
    dist (moving d α γ t ξ) (γ t) ≤ α*d (γ t) := by
  unfold moving
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hd)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hξ (mul_nonneg ha hd)

/-- Exact differential of u along one moving sample, together with the sharp
relative-ball speed/clearance factor. No spatial derivative of d is assumed. -/
theorem moving_integrand_bound (d : V → ℝ) (hd : LipschitzWith 1 d)
    (u : V → ℝ) (α : ℝ) (ha : 0 ≤ α) (ha' : α < 1)
    (γ : ℝ → V) (t dh : ℝ) (v ξ : V) (hξ : ‖ξ‖ ≤ 1)
    (hγ : HasDerivAt γ v t) (hcomp : HasDerivAt (fun s => d (γ s)) dh t)
    (hpos : 0 < d (γ t)) (hu : DifferentiableAt ℝ u (moving d α γ t ξ)) :
    HasDerivAt (fun s => u (moving d α γ s ξ))
      (fderiv ℝ u (moving d α γ t ξ) (movingDerivative α dh v ξ)) t ∧
    d (γ t) * |fderiv ℝ u (moving d α γ t ξ) (movingDerivative α dh v ξ)| ≤
      ((1+α)/(1-α))*‖v‖*kernel d u (moving d α γ t ξ) := by
  have hclear := HardyQHPath.relative_ball_clearance d hd (γ t) (moving d α γ t ξ) α
    (moving_dist_bound d α γ t ξ ha hpos.le hξ)
  have hs := moving_speed_bound α dh v ξ ha hξ (HardyQHPath.lipschitz_comp_deriv_bound d hd hγ hcomp)
  refine ⟨hu.hasFDerivAt.comp_hasDerivAt t (moving_hasDerivAt d α γ t dh v ξ hγ hcomp), ?_⟩
  let A := ‖fderiv ℝ u (moving d α γ t ξ)‖
  have hA : 0 ≤ A := norm_nonneg _
  have h1 : 0 < 1-α := by linarith
  have h2 : d (γ t) ≤ d (moving d α γ t ξ)/(1-α) := by
    apply (le_div_iff₀ h1).mpr
    simpa [mul_comm] using hclear.1
  have hOp : |fderiv ℝ u (moving d α γ t ξ) (movingDerivative α dh v ξ)| ≤ A*‖movingDerivative α dh v ξ‖ := by
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have hop2 := hOp.trans (mul_le_mul_of_nonneg_left hs hA)
  calc
    _ ≤ d (γ t)*(A*((1+α)*‖v‖)) := mul_le_mul_of_nonneg_left hop2 hpos.le
    _ ≤ (d (moving d α γ t ξ)/(1-α))*(A*((1+α)*‖v‖)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by unfold kernel A; ring

/-- Uniform Lipschitz bound in the curve parameter for each sample of the unit ball. -/
theorem moving_lipschitz (d : V → ℝ) (hd : LipschitzWith 1 d) (α : ℝ) (ha : 0 ≤ α)
    (γ : ℝ → V) (C : ℝ≥0) (hγ : LipschitzWith C γ) (ξ : V) (hξ : ‖ξ‖ ≤ 1) :
    LipschitzWith (Real.toNNReal ((1+α)*(C:ℝ))) (fun s => moving d α γ s ξ) := by
  apply LipschitzWith.of_dist_le'
  intro t s
  have hdγ := (hd.comp hγ).dist_le_mul t s
  have hγ' := hγ.dist_le_mul t s
  simp only [one_mul] at hdγ
  unfold moving
  rw [dist_eq_norm, show γ t + (α*d (γ t)) • ξ - (γ s + (α*d (γ s)) • ξ) =
      (γ t-γ s) + (α*(d (γ t)-d (γ s)))•ξ by rw [mul_sub, sub_smul]; abel]
  calc
    _ ≤ ‖γ t-γ s‖ + ‖(α*(d (γ t)-d (γ s)))•ξ‖ := norm_add_le _ _
    _ = dist (γ t) (γ s) + α*dist (d (γ t)) (d (γ s))*‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, dist_eq_norm, Real.dist_eq]
    _ ≤ (C:ℝ)*dist t s + α*((C:ℝ)*dist t s)*1 := by
      apply add_le_add hγ'
      apply mul_le_mul (mul_le_mul_of_nonneg_left hdγ ha) hξ (norm_nonneg _) (by positivity)
    _ = _ := by ring

section Average
variable [MeasurableSpace V] [BorelSpace V]

/-- The probability-measure power-mean inequality, via actual Mathlib Lp
monotonicity. Finite pth-power integral guarantees the relevant finite norm. -/
theorem probability_power_mean {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (p : ℝ) (hp : 1 ≤ p) (f : X → ℝ)
    (hf : AEStronglyMeasurable f ν) (hint : Integrable (fun x => ‖f x‖^p) ν) :
    ∫ x, ‖f x‖ ∂ν ≤ (∫ x, ‖f x‖^p ∂ν)^(1/p) := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : q.toReal=p := ENNReal.toReal_ofReal hp0.le
  have hq1 : 1 ≤ q := by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hLp : MemLp f q ν := (integrable_norm_rpow_iff hf hq0 hqt).mp (by simpa [hqr] using hint)
  have hb : lpNorm f 1 ν ≤ lpNorm f q ν := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hLp.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  rw [lpNorm_one_eq_integral_norm hf, lpNorm_eq_integral_norm_rpow_toReal hq0 hqt hf, hqr] at hb
  simpa only [one_div] using hb

def movingAverage (ν : Measure V) (d : V → ℝ) (u : V → ℝ) (α : ℝ)
    (γ : ℝ → V) (t : ℝ) : ℝ := ∫ ξ, u (moving d α γ t ξ) ∂ν

/-- Derivative under the fixed probability average. The sampling parameter is
fixed, and the varying radius is part of `moving`. The uniform Lipschitz
bound follows from the actual moving path, not from an assumed derivative. -/
theorem movingAverage_hasDerivAt (ν : Measure V) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν, ‖ξ‖ ≤ 1) (d : V → ℝ) (hd : LipschitzWith 1 d)
    (u : V → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ ∞ u)
    (α : ℝ) (ha : 0 ≤ α) (γ : ℝ → V) (Cg : ℝ≥0) (hγlip : LipschitzWith Cg γ)
    (t dh : ℝ) (v : V) (hγ : HasDerivAt γ v t) (hcomp : HasDerivAt (fun s => d (γ s)) dh t)
    (hFint : Integrable (fun ξ => u (moving d α γ t ξ)) ν) :
    Integrable (fun ξ => fderiv ℝ u (moving d α γ t ξ) (movingDerivative α dh v ξ)) ν ∧
    HasDerivAt (movingAverage ν d u α γ)
      (∫ ξ, fderiv ℝ u (moving d α γ t ξ) (movingDerivative α dh v ξ) ∂ν) t := by
  let B : ℝ := (Cu:ℝ)*((1+α)*(Cg:ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) (bound := fun _ => B)
    univ_mem ?_ hFint ?_ ?_ (integrable_const _) ?_
  · filter_upwards with s
    apply Continuous.aestronglyMeasurable
    unfold moving
    fun_prop
  · apply Continuous.aestronglyMeasurable
    have hc := hu.continuous_fderiv (by simp : (∞:WithTop ℕ∞) ≠ 0)
    unfold moving movingDerivative
    fun_prop
  · filter_upwards [hν] with ξ hξ
    apply LipschitzWith.lipschitzOnWith
    have h := hulip.comp (moving_lipschitz d hd α ha γ Cg hγlip ξ hξ)
    rw [Real.nnabs_of_nonneg hB]
    apply LipschitzWith.of_dist_le'
    intro a b
    have hb := h.dist_le_mul a b
    convert hb using 1
    · simp
    · simp [B, Real.coe_toNNReal _ (show 0 ≤ (1+α)*(Cg:ℝ) by positivity)]
  · filter_upwards with ξ
    exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (moving_hasDerivAt d α γ t dh v ξ hγ hcomp)

/-- The exact derivative factor after probability averaging and the actual
Lp power mean. Only standard integrability of the displayed sample functions
is retained as a premise; no derivative or inequality for the average is
postulated. -/
theorem movingAverage_gradient_bound (ν : Measure V) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν, ‖ξ‖ ≤ 1) (d : V → ℝ) (hd : LipschitzWith 1 d)
    (u : V → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ ∞ u)
    (α : ℝ) (ha : 0 ≤ α) (ha' : α < 1)
    (γ : ℝ → V) (Cg : ℝ≥0) (hγlip : LipschitzWith Cg γ)
    (t dh : ℝ) (v : V) (hγ : HasDerivAt γ v t) (hcomp : HasDerivAt (fun s => d (γ s)) dh t)
    (hpos : 0 < d (γ t)) (p : ℝ) (hp : 1 ≤ p)
    (hFint : Integrable (fun ξ => u (moving d α γ t ξ)) ν)
    (hGint : Integrable (fun ξ => kernel d u (moving d α γ t ξ)) ν)
    (hGpow : Integrable (fun ξ => ‖kernel d u (moving d α γ t ξ)‖^p) ν) :
    d (γ t)*|deriv (movingAverage ν d u α γ) t| ≤
      ((1+α)/(1-α))*‖v‖*(∫ ξ, (kernel d u (moving d α γ t ξ))^p ∂ν)^(1/p) := by
  obtain ⟨hi,hder⟩ := movingAverage_hasDerivAt ν hν d hd u Cu hulip hu α ha γ Cg hγlip t dh v hγ hcomp hFint
  let D := fun ξ => fderiv ℝ u (moving d α γ t ξ) (movingDerivative α dh v ξ)
  let G := fun ξ => kernel d u (moving d α γ t ξ)
  let A := ((1+α)/(1-α))*‖v‖
  have hA : 0 ≤ A := mul_nonneg (factor_pos α ha ha').le (norm_nonneg _)
  have hG0 : ∀ᵐ ξ ∂ν, 0 ≤ G ξ := by
    filter_upwards [hν] with ξ hξ
    have hclear := HardyQHPath.relative_ball_clearance d hd (γ t) (moving d α γ t ξ) α
      (moving_dist_bound d α γ t ξ ha hpos.le hξ)
    exact mul_nonneg ((mul_pos (sub_pos.mpr ha') hpos).le.trans hclear.1) (norm_nonneg _)
  have hbound : ∀ᵐ ξ ∂ν, d (γ t)*|D ξ| ≤ A*G ξ := by
    filter_upwards [hν] with ξ hξ
    exact (moving_integrand_bound d hd u α ha ha' γ t dh v ξ hξ hγ hcomp hpos
      (hu.differentiable (by simp) _)).2
  have hmean := probability_power_mean ν p hp G hGint.aestronglyMeasurable hGpow
  have heq : (∫ ξ, ‖G ξ‖^p ∂ν) = ∫ ξ, G ξ^p ∂ν := by
    apply integral_congr_ae
    filter_upwards [hG0] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg hξ]
  have heq1 : (∫ ξ, ‖G ξ‖ ∂ν) = ∫ ξ, G ξ ∂ν := by
    apply integral_congr_ae
    filter_upwards [hG0] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg hξ]
  rw [hder.deriv]
  change d (γ t)*|∫ ξ, D ξ ∂ν| ≤ A*(∫ ξ, G ξ^p ∂ν)^(1/p)
  calc
    _ ≤ d (γ t)*(∫ ξ, |D ξ| ∂ν) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hpos.le
    _ = ∫ ξ, d (γ t)*|D ξ| ∂ν := by rw [integral_const_mul]
    _ ≤ ∫ ξ, A*G ξ ∂ν := integral_mono_ae (hi.abs.const_mul _) (hGint.const_mul _) hbound
    _ = A*(∫ ξ, G ξ ∂ν) := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [heq,heq1] using hmean) hA

end Average

section UnitBall
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ]

/-- The actual normalized Euclidean unit-ball measure on a finite-dimensional
normed space. Its total mass is one, with no arbitrary probability premise. -/
def unitBallProbability : Measure V := (μ (closedBall (0:V) 1))⁻¹ • μ.restrict (closedBall (0:V) 1)

omit [BorelSpace V] in
theorem unitBallProbability_isProbability : IsProbabilityMeasure (unitBallProbability μ) := by
  constructor
  unfold unitBallProbability
  rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_closedBall_pos μ (0:V) zero_lt_one).ne' measure_closedBall_lt_top.ne

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
theorem unitBallProbability_ae_norm : ∀ᵐ ξ ∂unitBallProbability μ, ‖ξ‖ ≤ 1 := by
  rw [ae_iff]
  unfold unitBallProbability
  rw [smul_apply, Measure.restrict_apply (by measurability : MeasurableSet {ξ : V | ¬ ‖ξ‖ ≤ 1})]
  have he : {ξ : V | ¬ ‖ξ‖ ≤ 1} ∩ closedBall (0:V) 1 = ∅ := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [he, measure_empty, smul_zero]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- Identification with the ordinary normalized fixed-ball integral. -/
theorem unitBallProbability_integral (f : V → ℝ) :
    ∫ ξ, f ξ ∂unitBallProbability μ =
      (μ (closedBall (0:V) 1)).toReal⁻¹ * ∫ ξ in closedBall (0:V) 1, f ξ ∂μ := by
  unfold unitBallProbability
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

#print axioms unitBallProbability_isProbability
#print axioms unitBallProbability_ae_norm
#print axioms unitBallProbability_integral
end UnitBall



#print axioms probability_power_mean
#print axioms movingAverage_hasDerivAt
#print axioms movingAverage_gradient_bound
#print axioms moving_hasDerivAt
#print axioms moving_speed_bound
#print axioms moving_dist_bound
#print axioms moving_integrand_bound
#print axioms moving_lipschitz
end
end HardyMovingAverage

end AvkhadievHardyProblem8
