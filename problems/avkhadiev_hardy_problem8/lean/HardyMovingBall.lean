module
public import problems.avkhadiev_hardy_problem8.lean.HardyMovingAverage
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory MeasureTheory.Measure Metric Set Module
open scoped NNReal ENNReal Pointwise Topology ContDiff
namespace HardyMovingBall
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ]

/-- Actual affine substitution: normalized integral over the unit ball equals
normalized integral over the ball centered at x with radius R. -/
theorem affine_unitBall_average (f : V → ℝ) (x : V) (R : ℝ) (hR : 0 < R) :
    ∫ ξ, f (x+R•ξ) ∂HardyMovingAverage.unitBallProbability μ =
      (μ (closedBall x R)).toReal⁻¹ * ∫ z in closedBall x R, f z ∂μ := by
  rw [HardyMovingAverage.unitBallProbability_integral]
  have hs : (∫ ξ in closedBall (0:V) 1, f (x+R•ξ) ∂μ) =
      (R^finrank ℝ V)⁻¹ * ∫ z in closedBall (0:V) R, f (x+z) ∂μ := by
    simpa only [smul_unitClosedBall_of_nonneg hR.le, smul_eq_mul] using
      Measure.setIntegral_comp_smul_of_pos μ (fun z => f (x+z)) (closedBall (0:V) 1) hR
  have himage : (fun z : V => x+z) '' closedBall (0:V) R = closedBall x R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hw
    · intro hz
      refine ⟨z-x, ?_, by abel_nf⟩
      simpa [mem_closedBall, dist_eq_norm] using hz
  have ht : (∫ z in closedBall (0:V) R, f (x+z) ∂μ) = ∫ z in closedBall x R, f z ∂μ := by
    rw [← himage]
    exact ((measurePreserving_add_left μ x).setIntegral_image_emb
      (Homeomorph.addLeft x).isClosedEmbedding.measurableEmbedding f (closedBall (0:V) R)).symm
  rw [hs,ht, Measure.addHaar_closedBall' μ x hR.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
  ring

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Exact three-dimensional prefactor for the weighted-ball p-power integral. -/
def localConstant (α : ℝ) : ℝ :=
  (1+α)^2 / (α^3*(volume (closedBall (0:E3) 1)).toReal)

/-- The probability-average p-power of the actual kernel is bounded by the
weighted physical-ball integral, with C_α/d(x). This uses the upper clearance
bound and cubic Haar ball volume, and C_α is independent of p. -/
theorem local_weighted_mean (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (x : E3) (hx : x ∉ F) (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (u : E3 → ℝ) (hu : ContDiff ℝ ∞ u) (p : ℝ) (hp : 0 < p) :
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

/-- The probability-average integral of any continuous function exists because
its physical support is the fixed compact ball. -/
theorem unitBallProbability_integrable_continuous (f : V → ℝ) (hf : Continuous f) :
    Integrable f (HardyMovingAverage.unitBallProbability μ) := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall (0:V) 1)
  unfold HardyMovingAverage.unitBallProbability
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (measure_closedBall_pos μ (0:V) zero_lt_one).ne')

/-- Actual three-dimensional local derivative estimate for the spatially
averaged test function, with the physical weighted ball integral. Its
integrability premises are discharged by continuity on compact balls. -/
theorem moving_average_local_bound (F : Set E3) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E3 → ℝ) (Cu : ℝ≥0) (hulip : LipschitzWith Cu u) (hu : ContDiff ℝ ∞ u)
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
  have hb := HardyMovingAverage.movingAverage_gradient_bound ν hν d hd u Cu hulip hu α ha.le ha' γ Cg hγlip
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

/-- The straight segment from the centre to a relative-ball point stays in
Ω and has quasihyperbolic length at most α/(1−α). For α<1/2 this is below one.
The speed is the actual norm of the segment derivative. -/
theorem relative_ball_segment_length {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Set W) (hF : IsClosed F) (hne : F.Nonempty) (x y : W) (hx : x ∉ F)
    (α : ℝ) (ha : 0 ≤ α) (ha' : α < 1)
    (hball : dist y x ≤ α * Metric.infDist x F) :
    let γ := fun t : ℝ => x+t•(y-x)
    (∀ t ∈ Icc (0:ℝ) 1, γ t ∉ F) ∧
    (∀ t, HasDerivAt γ (y-x) t) ∧
    HardyQHPath.qhLength (fun t => Metric.infDist (γ t) F) (fun _ => ‖y-x‖) 0 1 ≤ α/(1-α) := by
  dsimp only
  let γ := fun t : ℝ => x+t•(y-x)
  let d := fun z : W => Metric.infDist z F
  have hpos : 0 < d x := (hF.notMem_iff_infDist_pos hne).mp hx
  have hrel : ∀ t ∈ Icc (0:ℝ) 1, (γ t) ∉ F ∧ (1-α)*d x ≤ d (γ t) ∧ d (γ t) ≤ (1+α)*d x := by
    intro t ht
    apply HardyQHPath.relative_complement_ball_clearance F hF hne x (γ t) hx α ha'
    have he : dist (γ t) x = t * dist y x := by
      dsimp [γ]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, ← dist_eq_norm]
    rw [he]
    calc
      t*dist y x ≤ 1*dist y x := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
      _ = dist y x := one_mul _
      _ ≤ _ := hball
  have hder : ∀ t, HasDerivAt γ (y-x) t := by
    intro t
    have hh := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const (y-x))
    have heq : γ = ((fun _ : ℝ => x) + fun s : ℝ => id s • (y-x)) := by ext s; rfl
    rw [heq]
    simpa only [zero_add, one_smul] using hh
  refine ⟨fun t ht => (hrel t ht).1, hder,?_⟩
  unfold HardyQHPath.qhLength HardyQHPath.qhDensity
  have hcont : ContinuousOn (fun t : ℝ => ‖y-x‖ / d (γ t)) (uIcc 0 1) := by
    apply continuousOn_const.div (((Metric.continuous_infDist_pt F).comp (by unfold γ; fun_prop)).continuousOn)
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact ((hF.notMem_iff_infDist_pos hne).mp (hrel t ht').1).ne'
  have hi := hcont.intervalIntegrable (μ := volume)
  have hic : IntervalIntegrable (fun _ : ℝ => α/(1-α)) volume 0 1 := intervalIntegrable_const
  have hpoint : ∀ t ∈ Icc (0:ℝ) 1, ‖y-x‖ / d (γ t) ≤ α/(1-α) := by
    intro t ht
    have hdt : 0 < d (γ t) := (hF.notMem_iff_infDist_pos hne).mp (hrel t ht).1
    have h1 : 0 < 1-α := by linarith
    apply (div_le_div_iff₀ hdt h1).2
    have hball' : ‖y-x‖ ≤ α*d x := by simpa [dist_eq_norm] using hball
    calc
      ‖y-x‖*(1-α) ≤ α*d x*(1-α) := mul_le_mul_of_nonneg_right hball' h1.le
      _ = α*((1-α)*d x) := by ring
      _ ≤ α*d (γ t) := mul_le_mul_of_nonneg_left (hrel t ht).2.1 ha
  have hb : (∫ t in (0:ℝ)..1, ‖y-x‖ / d (γ t)) ≤ ∫ t in (0:ℝ)..1, α/(1-α) := by
    exact intervalIntegral.integral_mono_on (by norm_num) hi hic hpoint
  simpa using hb

#print axioms relative_ball_segment_length
#print axioms unitBallProbability_integrable_continuous
#print axioms moving_average_local_bound
#print axioms affine_unitBall_average
#print axioms local_weighted_mean
end
end HardyMovingBall

end AvkhadievHardyProblem8
