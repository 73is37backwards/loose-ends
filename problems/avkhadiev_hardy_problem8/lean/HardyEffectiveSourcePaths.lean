module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceTests
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectivePathDataSupport
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal ContDiff Topology
namespace HardyEffectiveSourcePaths
noncomputable section
open Classical HardyEffectiveSourceWeights HardyEffectiveSourceTests
open HardyEffectivePathData HardyEffectiveTransportConstants HardyEffectiveFinal
abbrev E := HardyEffectiveSourceWeights.E3

/-- An actual Lipschitz path on [0,1] with verified clearance and integral
quasihyperbolic length, and its relative balls in a measurable control region.
This is geometric path data, not a bound on a test or its average. -/
structure PathWitness (F B : Set E) (x y : E) (L : ℝ) where
  curve : ℝ → E
  lip : ℝ≥0
  lipschitz : LipschitzWith lip curve
  start : curve 0 = x
  finish : curve 1 = y
  avoid : ∀ t ∈ Icc (0:ℝ) 1, curve t ∉ F
  length : HardyQHPath.qhLength (fun t => infDist (curve t) F) (fun t => ‖deriv curve t‖) 0 1 ≤ L
  balls : ∀ t ∈ Icc (0:ℝ) 1, closedBall (curve t) (alpha*infDist (curve t) F) ⊆ B

theorem smoothed_at_curve (F : Set E) (u : E → ℝ) (γ : ℝ → E) (t : ℝ) :
    HardyMovingAverage.movingAverage (HardyMovingAverage.unitBallProbability volume)
      (fun z => infDist z F) u alpha γ t =
    HardySmoothingError.smoothed F alpha u (γ t) := by
  unfold HardyMovingAverage.movingAverage HardyMovingAverage.moving HardySmoothingError.smoothed HardySmoothingError.shift
  simp

/-- Apply the verified C¹ moving-path theorem to an actual source test using
the exact physical energy integral, now expressed in the weighted measure. -/
theorem source_path_bound (F B : Set E) (hF : IsClosed F) (hne : F.Nonempty)
    (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ)
    (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (x y : E) (L s p : ℝ) (hL : 0 ≤ L) (hs0 : 0 < s) (hclear : s ≤ infDist x F)
    (hp : 1 ≤ p) (hpath : Nonempty (PathWitness F B x y L)) :
    |HardySmoothingError.smoothed F alpha u x-HardySmoothingError.smoothed F alpha u y| ≤
      A*L*((C*Real.exp L/s)*∫ z in B, power F u p z ∂HardySmoothingNorm.weightedMeasure F)^(1/p) := by
  obtain ⟨P⟩ := hpath
  obtain ⟨Cu,hulip⟩ := c1_compact_lipschitz u hu hcomp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hi := physical_path_energy_integrable F B hF hne hB hsub u hu hcomp hs p hp0
  have hstart : s ≤ infDist (P.curve 0) F := by rwa [P.start]
  have hh := HardyMovingPathC1.moving_path_bound F hF hne u Cu hulip hu alpha
    HardySmoothingNorm.alpha_pos HardySmoothingNorm.alpha_lt_one P.curve P.lip P.lipschitz
    0 1 L s zero_le_one hL hs0 P.avoid hstart P.length B hB P.balls p hp hi
  rw [smoothed_at_curve,smoothed_at_curve,P.start,P.finish,abs_sub_comm] at hh
  unfold A C
  rw [weighted_energy_setIntegral F B hB hsub u p]
  exact hh

/-- Uniform child-path cost uses the independent common bound 180 only inside
the p-root; the actual edge length stays in the prefactor. -/
theorem source_edge_bound (F B : Set E) (hF : IsClosed F) (hne : F.Nonempty)
    (hB : MeasurableSet B) (hsub : B ⊆ Fᶜ)
    (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (x y : E) (L s p : ℝ) (hL : 0 ≤ L) (hL' : L ≤ 180) (hs0 : 0 < s) (hclear : s ≤ infDist x F)
    (hp : 1 ≤ p) (hpath : Nonempty (PathWitness F B x y L)) :
    |HardySmoothingError.smoothed F alpha u x-HardySmoothingError.smoothed F alpha u y| ≤
      A*L*((edgeK/s)*∫ z in B, power F u p z ∂HardySmoothingNorm.weightedMeasure F)^(1/p) := by
  have hh := source_path_bound F B hF hne hB hsub u hu hcomp hs x y L s p hL hs0 hclear hp hpath
  apply hh.trans
  have hA : 0 ≤ A := by unfold A alpha; norm_num
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hL)
  have hi : 0 ≤ ∫ z in B, power F u p z ∂HardySmoothingNorm.weightedMeasure F :=
    integral_nonneg (power_nonneg F u p)
  apply Real.rpow_le_rpow (mul_nonneg (div_nonneg (mul_nonneg C_nonneg (Real.exp_pos _).le) hs0.le) hi) _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL') C_nonneg) hs0.le

#print axioms smoothed_at_curve
#print axioms source_path_bound
#print axioms source_edge_bound
end
end HardyEffectiveSourcePaths

end AvkhadievHardyProblem8
