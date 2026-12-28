module
public import problems.avkhadiev_hardy_problem8.lean.HardySegmentPathWitness
public import problems.avkhadiev_hardy_problem8.lean.HardyPartialPolyCost
public import problems.avkhadiev_hardy_problem8.lean.HardyActualQHBalls
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceWeights
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory Filter Function Topology AffineMap
open scoped ENNReal NNReal ContDiff Topology
namespace HardyPolyCostTransport
noncomputable section
open Classical HardyGlobalPathLift HardyObstacleDetour HardyActualQHBalls HardyPartialPolyCost
open HardyEffectiveSourceWeights HardyEffectiveSourcePaths HardyEffectivePathData HardyEffectiveFinal
abbrev E := HardyEffectiveSourceWeights.E3

theorem A_nonneg : 0 ≤ A := by unfold A alpha; norm_num

/-- Summing exact C¹ segment estimates retains the actual total polygonal
cost in the prefactor and one exponential of total cost in the p-root.
The clearance lower bound is propagated at each concatenation. -/
theorem poly_transport (B : Set E) (hB : MeasurableSet B) (hsub : B ⊆ globalFᶜ)
    (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ globalFᶜ)
    (p : ℝ) (hp : 1 ≤ p) {x y : E} {L : ℝ}
    (hpath : PolyCost globalFᶜ globalD x y L) (s : ℝ) (hs0 : 0 < s) (hclear : s ≤ globalD x)
    (hcontrol : ∀ z c, c≤L → PolyCost globalFᶜ globalD x z c → closedBall z (alpha*globalD z) ⊆ B) :
    |HardySmoothingError.smoothed globalF alpha u x-HardySmoothingError.smoothed globalF alpha u y| ≤
      A*L*((C*Real.exp L/s)*∫ z in B, power globalF u p z ∂HardySmoothingNorm.weightedMeasure globalF)^(1/p) := by
  let J := ∫ z in B, power globalF u p z ∂HardySmoothingNorm.weightedMeasure globalF
  have hJ : 0 ≤ J := integral_nonneg (power_nonneg globalF u p)
  induction hpath generalizing s with
  | @edge x y hseg hint =>
    have hballs : ∀ z ∈ segment ℝ x y, closedBall z (alpha*globalD z) ⊆ B := by
      intro z hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      have hh := segmentCost_partial x y hseg t ht
      exact hcontrol _ _ hh.1 hh.2
    exact source_path_bound globalF B globalF_closed globalF_ne hB hsub u hu hcomp hs
      x y (segmentCost globalD x y) s p
      (segmentCost_nonneg (fun _ hz => globalD_pos hz) hseg) hs0 hclear hp
      (HardySegmentPathWitness.segmentWitness globalF B x y hseg hballs)
  | @trans x y z l m h₁ h₂ ih₁ ih₂ =>
    have hl : 0 ≤ l := (polyCost_endpoints h₁).2.2
    have hm : 0 ≤ m := (polyCost_endpoints h₂).2.2
    have h1 := ih₁ s hs0 hclear (fun w c hc h => hcontrol w c (by linarith) h)
    let s' := s*Real.exp (-l)
    have hs' : 0 < s' := mul_pos hs0 (Real.exp_pos _)
    have hclear' : s' ≤ globalD y :=
      (mul_le_mul_of_nonneg_right hclear (Real.exp_pos _).le).trans (polyCost_endpoint_bounds h₁).1
    have h2 := ih₂ s' hs' hclear' (fun w c hc h => hcontrol w (l+c) (by linarith) (h₁.trans h))
    let v := HardySmoothingError.smoothed globalF alpha u
    let T := ((C*Real.exp (l+m)/s)*J)^(1/p)
    have hcoef1 : C*Real.exp l/s ≤ C*Real.exp (l+m)/s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) C_nonneg) hs0.le
    have hcoef2 : C*Real.exp m/s' = C*Real.exp (l+m)/s := by
      unfold s'
      rw [Real.exp_add,Real.exp_neg]
      field_simp [(Real.exp_pos l).ne',hs0.ne']
    have hbase1 : 0 ≤ (C*Real.exp l/s)*J :=
      mul_nonneg (div_nonneg (mul_nonneg C_nonneg (Real.exp_pos _).le) hs0.le) hJ
    have hroot1 : ((C*Real.exp l/s)*J)^(1/p) ≤ T :=
      Real.rpow_le_rpow hbase1 (mul_le_mul_of_nonneg_right hcoef1 hJ) (by positivity)
    have h1' : |v x-v y| ≤ A*l*T := h1.trans (mul_le_mul_of_nonneg_left hroot1 (mul_nonneg A_nonneg hl))
    have h2' : |v y-v z| ≤ A*m*T := by rw [hcoef2] at h2; exact h2
    change |v x-v z| ≤ A*(l+m)*T
    calc
      _ = |(v x-v y)+(v y-v z)| := by congr 1; ring
      _ ≤ |v x-v y|+|v y-v z| := abs_add_le _ _
      _ ≤ A*l*T+A*m*T := add_le_add h1' h2'
      _ = _ := by ring

/-- Every point of a path prefix's actual closed relative ball has an
explicit further segment costing <1. Thus the whole polygon's relative
balls lie in the open polyBall of radius bigger than path cost plus 1. -/
theorem prefix_relative_ball {x z : E} {L c R : ℝ} (hc : c≤L) (hR : L+1≤R)
    (h : PolyCost globalFᶜ globalD x z c) :
    closedBall z (alpha*globalD z) ⊆ openPolyBall x R := by
  intro y hy
  have hz : z∈globalFᶜ := (polyCost_endpoints h).2.1
  have hd := globalD_pos hz
  have ha : alpha<1/2 := by unfold alpha; norm_num
  have hdist : dist z y<globalD z/2 := by
    rw [mem_closedBall,dist_comm] at hy
    exact hy.trans_lt (by nlinarith [mul_lt_mul_of_pos_right ha hd])
  obtain ⟨hh,hseg⟩ := relative_segment_cost z y hz hdist
  exact ⟨c+segmentCost globalD z y, by linarith,h.trans hseg⟩

theorem poly_transport_ball (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u)
    (hs : tsupport u ⊆ globalFᶜ) (p : ℝ) (hp : 1 ≤ p) {x y : E} {L : ℝ}
    (hpath : PolyCost globalFᶜ globalD x y L) (s R : ℝ) (hs0 : 0 < s) (hclear : s ≤ globalD x)
    (hR : L+1≤R) :
    |HardySmoothingError.smoothed globalF alpha u x-HardySmoothingError.smoothed globalF alpha u y| ≤
      A*L*((C*Real.exp L/s)*∫ z in openPolyBall x R, power globalF u p z
        ∂HardySmoothingNorm.weightedMeasure globalF)^(1/p) := by
  apply poly_transport (openPolyBall x R) (openPolyBall_measurable x R)
    (fun z hz => (polyBall_bounds (openPolyBall_subset hz)).2.1) u hu hcomp hs p hp hpath s hs0 hclear
  intro z c hc h
  exact prefix_relative_ball hc hR h

#print axioms poly_transport
#print axioms prefix_relative_ball
#print axioms poly_transport_ball
end
end HardyPolyCostTransport

end AvkhadievHardyProblem8
