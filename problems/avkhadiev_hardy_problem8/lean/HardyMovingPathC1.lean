module
public import problems.avkhadiev_hardy_problem8.lean.HardyMovingPath
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter Set Metric Module Topology
open scoped NNReal ENNReal Pointwise Topology ContDiff
namespace HardyMovingPathC1
noncomputable section
open HardyMovingAverage HardyMovingBall
section Average
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V]

/-- Derivative under the fixed probability average. The sampling parameter is
fixed, and the varying radius is part of `moving`. The uniform Lipschitz
bound follows from the actual moving path, not from an assumed derivative. -/
theorem movingAverage_hasDerivAt (ν : Measure V) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ξ ∂ν, ‖ξ‖ ≤ 1) (d : V → ℝ) (hd : LipschitzWith 1 d)
    (u : V → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ 1 u)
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
    have hc := hu.continuous_fderiv (by simp : (1:WithTop ℕ∞) ≠ 0)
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
    (u : V → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ 1 u)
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

/-- The probability-average p-power of the actual kernel is bounded by the
weighted physical-ball integral, with C_α/d(x). This uses the upper clearance
bound and cubic Haar ball volume, and C_α is independent of p. -/
theorem local_weighted_mean (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (x : E3) (hx : x ∉ F) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (u : E3 → ℝ) (hu : ContDiff ℝ 1 u) (p : ℝ) (hp : 0 < p) :
    (∫ ξ, (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u
      (x+(α*Metric.infDist x F)•ξ))^p ∂HardyMovingAverage.unitBallProbability volume) ≤
      localConstant α / Metric.infDist x F *
        ∫ z in closedBall x (α*Metric.infDist x F),
          (Metric.infDist z F)^(-2:ℝ) * (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p := by
  let d := fun z : E3 => Metric.infDist z F
  let G := HardyMovingAverage.kernel d u
  let R := α*d x
  let B := closedBall x R
  have hdpos : 0 < d x := (hF.notMem_iff_infDist_pos hne).mp hx
  have hR : 0 < R := mul_pos ha hdpos
  have hclear : ∀ z ∈ B, z ∉ F ∧ (1-α)*d x ≤ d z ∧ d z ≤ (1+α)*d x := by
    intro z hz
    exact HardyQHPath.relative_complement_ball_clearance F hF hne x z hx α ha' hz
  have hdz : ∀ z ∈ B, 0 < d z := fun z hz => (hF.notMem_iff_infDist_pos hne).mp (hclear z hz).1
  have hcontd : Continuous d := Metric.continuous_infDist_pt F
  have hcontG : Continuous G := by
    unfold G HardyMovingAverage.kernel
    exact hcontd.mul (hu.continuous_fderiv (by simp)).norm
  have hGp : Continuous (fun z => (G z)^p) := (Real.continuous_rpow_const hp.le).comp hcontG
  have hweight : ContinuousOn (fun z => d z ^ (-2:ℝ) * (G z)^p) B :=
    (hcontd.continuousOn.rpow_const (fun z hz => Or.inl (hdz z hz).ne')).mul hGp.continuousOn
  have hiG : IntegrableOn (fun z => (G z)^p) B := hGp.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hiW : IntegrableOn (fun z => d z ^ (-2:ℝ)*(G z)^p) B := hweight.integrableOn_compact (isCompact_closedBall _ _)
  let C := ((1+α)*d x)^2
  have hC : 0 ≤ C := sq_nonneg _
  have hbound : ∀ z ∈ B, (G z)^p ≤ C*(d z^(-2:ℝ)*(G z)^p) := by
    intro z hz
    have hdz' := hdz z hz
    have hG0 : 0 ≤ G z := mul_nonneg hdz'.le (norm_nonneg _)
    have hpG := Real.rpow_nonneg hG0 p
    have hD : (d z)^2 ≤ C := pow_le_pow_left₀ hdz'.le (hclear z hz).2.2 2
    have hcanc : d z^(-2:ℝ) = ((d z)^2)⁻¹ := by
      rw [Real.rpow_neg hdz'.le]
      norm_num
    rw [hcanc]
    have hmul := mul_le_mul_of_nonneg_right hD (mul_nonneg (inv_nonneg.mpr (sq_nonneg (d z))) hpG)
    convert hmul using 1
    field_simp
  have hI : (∫ z in B, (G z)^p) ≤ C*(∫ z in B, d z^(-2:ℝ)*(G z)^p) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hiG (hiW.const_mul C) measurableSet_closedBall hbound
  change (∫ ξ, (G (x+R•ξ))^p ∂HardyMovingAverage.unitBallProbability volume) ≤ _
  rw [affine_unitBall_average volume (fun z => (G z)^p) x R hR]
  have hcoef : (volume B).toReal⁻¹ * C = localConstant α/d x := by
    unfold B C R localConstant
    rw [Measure.addHaar_closedBall' (volume : Measure E3) x hR.le, finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    have hv : 0 < (volume (closedBall (0:E3) 1)).toReal := ENNReal.toReal_pos
      (measure_closedBall_pos volume (0:E3) zero_lt_one).ne' measure_closedBall_lt_top.ne
    field_simp [ha.ne', hdpos.ne', hv.ne']
    ring
  calc
    _ ≤ (volume B).toReal⁻¹*(C*(∫ z in B, d z^(-2:ℝ)*(G z)^p)) :=
      mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = _ := by rw [← mul_assoc, hcoef]

/-- Actual three-dimensional local derivative estimate for the spatially
averaged test function, with the physical weighted ball integral. Its
integrability premises are discharged by continuity on compact balls. -/
theorem moving_average_local_bound (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ 1 u)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (γ : ℝ → E3) (Cg : ℝ≥0) (hγlip : LipschitzWith Cg γ)
    (t dh : ℝ) (v : E3) (hγ : HasDerivAt γ v t)
    (hcomp : HasDerivAt (fun s => Metric.infDist (γ s) F) dh t)
    (hx : γ t ∉ F) (p : ℝ) (hp : 1 ≤ p) :
    Metric.infDist (γ t) F * |deriv (HardyMovingAverage.movingAverage
      (HardyMovingAverage.unitBallProbability volume) (fun z => Metric.infDist z F) u α γ) t| ≤
      ((1+α)/(1-α))*‖v‖ * (localConstant α / Metric.infDist (γ t) F *
        ∫ z in closedBall (γ t) (α*Metric.infDist (γ t) F),
          (Metric.infDist z F)^(-2:ℝ) * (HardyMovingAverage.kernel (fun z => Metric.infDist z F) u z)^p)^(1/p) := by
  let ν := HardyMovingAverage.unitBallProbability (volume : Measure E3)
  let : IsProbabilityMeasure ν := HardyMovingAverage.unitBallProbability_isProbability volume
  have hν := HardyMovingAverage.unitBallProbability_ae_norm (volume : Measure E3)
  let d := fun z : E3 => Metric.infDist z F
  have hd : LipschitzWith 1 d := Metric.lipschitz_infDist_pt F
  have hpos : 0 < d (γ t) := (hF.notMem_iff_infDist_pos hne).mp hx
  let Y := fun ξ => HardyMovingAverage.moving d α γ t ξ
  have hY : Continuous Y := by unfold Y HardyMovingAverage.moving; fun_prop
  have hFint := unitBallProbability_integrable_continuous (volume : Measure E3) (fun ξ => u (Y ξ)) (hu.continuous.comp hY)
  let G := fun ξ => HardyMovingAverage.kernel d u (Y ξ)
  have hGcont : Continuous G := ((Metric.continuous_infDist_pt F).mul (hu.continuous_fderiv (by simp)).norm).comp hY
  have hGi := unitBallProbability_integrable_continuous (volume : Measure E3) G hGcont
  have hGpi := unitBallProbability_integrable_continuous (volume : Measure E3) (fun ξ => ‖G ξ‖^p)
    ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp hGcont.norm)
  have hb := movingAverage_gradient_bound ν hν d hd u Cu hulip hu α ha.le ha' γ Cg hγlip
    t dh v hγ hcomp hpos p hp hFint hGi hGpi
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (HardyMovingAverage.factor_pos α ha.le ha').le (norm_nonneg v))
  apply Real.rpow_le_rpow _ _ (by positivity)
  · apply integral_nonneg_of_ae
    filter_upwards [hν] with ξ hξ
    have hz := HardyQHPath.relative_ball_clearance d hd (γ t) (Y ξ) α
      (HardyMovingAverage.moving_dist_bound d α γ t ξ ha.le hpos.le hξ)
    exact Real.rpow_nonneg (mul_nonneg ((mul_pos (sub_pos.mpr ha') hpos).le.trans hz.1) (norm_nonneg _)) _
  · exact local_weighted_mean F hF hne (γ t) hx α ha ha' u hu p (by linarith)

open intervalIntegral

/-- Actual integrated path estimate under the explicit geometric inclusion
of all relative balls in a common measurable region. The integration uses
Rademacher and the AC FTC for a globally Lipschitz polygonal curve (or any
such Lipschitz curve). `s` is a positive lower bound for anchor clearance.
The constant inside the p-root is independent of p. -/
theorem moving_path_bound (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ 1 u)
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
    (HardyMovingPath.movingAverage_lipschitz d hdlip u Cu hulip α ha.le γ Cg hγlip).lipschitzOnWith.absolutelyContinuousOnInterval
  have hbound : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv avg t| ≤ (A*(C*M)^(1/p))*density t := by
    filter_upwards [ae_restrict_of_ae hγdiff, ae_restrict_of_ae hdγdiff, ae_restrict_mem measurableSet_Icc] with t ht ht' htab
    have hloc := moving_average_local_bound F hF hne u Cu hulip hu α ha ha' γ Cg hγlip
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


#print axioms movingAverage_hasDerivAt
#print axioms movingAverage_gradient_bound
#print axioms local_weighted_mean
#print axioms moving_average_local_bound
#print axioms moving_path_bound
end
end HardyMovingPathC1

end AvkhadievHardyProblem8
