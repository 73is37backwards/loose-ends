module
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric MeasureTheory intervalIntegral
open HardyObstacleDetour HardyGlobalPathLift
namespace HardyPartialPolyCost
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem lineMap_dist_left (x y : E) (t : ℝ) (ht : 0≤t) :
    dist x (AffineMap.lineMap x y t)=t*dist x y := by
  rw [dist_comm x (AffineMap.lineMap x y t),dist_eq_norm,AffineMap.lineMap_apply_module',
    add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,dist_comm x y,dist_eq_norm]

/-- Exact partial cost under affine reparametrization. -/
theorem segmentCost_partial_identity (d : E → ℝ) (x y : E) (t : ℝ) (ht : 0≤t) :
    segmentCost d x (AffineMap.lineMap x y t)=∫ s in (0:ℝ)..t, segmentDensity d x y s := by
  unfold segmentCost
  have he : segmentDensity d x (AffineMap.lineMap x y t)=
      fun s => t*segmentDensity d x y (s*t) := by
    funext s
    unfold segmentDensity
    rw [lineMap_dist_left x y t ht,AffineMap.lineMap_lineMap_right,mul_div_assoc]
  rw [he,intervalIntegral.integral_const_mul]
  have h := smul_integral_comp_mul_right (segmentDensity d x y) (a := (0:ℝ)) (b := 1) t
  simpa only [smul_eq_mul,zero_mul,one_mul] using h

/-- Prefix segment subpath has no greater exact cost, and is itself an actual
polygonal path in the exterior. -/
theorem segmentCost_partial (x y : E) (hseg : segment ℝ x y⊆globalFᶜ)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let q := AffineMap.lineMap x y t
    segmentCost globalD x q≤segmentCost globalD x y ∧
    PolyCost globalFᶜ globalD x q (segmentCost globalD x q) := by
  let q := AffineMap.lineMap x y t
  have hsub : segment ℝ x q⊆segment ℝ x y :=
    (convex_segment x y).segment_subset (left_mem_segment ℝ x y) (lineMap_mem_segment ℝ x y ht)
  have hseg' := hsub.trans hseg
  have hfull := segmentDensity_integrable globalD_continuous.continuousOn (fun u hu => globalD_pos hu) hseg
  have hleft := hfull.mono_set (show uIcc (0:ℝ) t⊆uIcc 0 1 by rw [uIcc_of_le ht.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2)
  have hright := hfull.mono_set (show uIcc t (1:ℝ)⊆uIcc 0 1 by rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.1 le_rfl)
  have hsplit := integral_add_adjacent_intervals hleft hright
  have hn : 0≤∫ s in t..1, segmentDensity globalD x y s := by
    apply intervalIntegral.integral_nonneg ht.2
    intro s hs
    exact div_nonneg dist_nonneg (globalD_pos (hseg (lineMap_mem_segment ℝ x y ⟨ht.1.trans hs.1,hs.2⟩))).le
  change segmentCost globalD x q≤segmentCost globalD x y ∧ _
  refine ⟨?_,PolyCost.edge hseg' (segmentDensity_integrable globalD_continuous.continuousOn (fun u hu => globalD_pos hu) hseg')⟩
  rw [show q=AffineMap.lineMap x y t from rfl,segmentCost_partial_identity globalD x y t ht.1,segmentCost]
  linarith

/-- Strict relative Euclidean half-clearance displacement costs less than one. -/
theorem relative_segment_cost (x y : E) (hx : x∈globalFᶜ)
    (hy : dist x y<globalD x/2) :
    segmentCost globalD x y<1 ∧ PolyCost globalFᶜ globalD x y (segmentCost globalD x y) := by
  have hdx := globalD_pos hx
  have hy' : y∈ball x (globalD x/2) := by rw [mem_ball,dist_comm]; exact hy
  have hsegBall := (convex_ball x (globalD x/2)).segment_subset (mem_ball_self (by positivity)) hy'
  have hseg : segment ℝ x y⊆globalFᶜ :=
    hsegBall.trans ((ball_subset_ball (by change globalD x/2≤globalD x; linarith)).trans ball_infDist_subset_compl)
  have hclear : ∀ u∈segment ℝ x y, globalD x/2≤globalD u := by
    intro u hu
    have hh := (lipschitz_infDist_pt globalF).dist_le_mul u x
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    change |globalD u-globalD x|≤dist u x at hh
    have h := hsegBall hu
    change dist u x < globalD x/2 at h
    linarith [(abs_le.mp hh).1]
  have hc := segmentCost_le_of_clearance globalD_continuous.continuousOn
    (fun u hu => globalD_pos hu) hseg (by positivity : 0<globalD x/2) hclear
  refine ⟨hc.trans_lt ?_,PolyCost.edge hseg (segmentDensity_integrable globalD_continuous.continuousOn (fun u hu => globalD_pos hu) hseg)⟩
  exact (div_lt_iff₀ (by positivity : 0<globalD x/2)).mpr (by simpa using hy)

/-- Exact segment-cost symmetry by reversing the affine parameter. -/
theorem segmentCost_rev (d : E → ℝ) (x y : E) :
    segmentCost d y x=segmentCost d x y := by
  have he : segmentDensity d y x = fun t => segmentDensity d x y (1-t) := by
    funext t
    unfold segmentDensity
    rw [dist_comm y x,AffineMap.lineMap_apply_one_sub]
  unfold segmentCost
  rw [he,intervalIntegral.integral_comp_sub_left]
  simp

/-- Reversal of an actual finite polygonal path preserves its exact cost. -/
theorem polyCost_rev {x y : E} {L : ℝ} (h : PolyCost globalFᶜ globalD x y L) :
    PolyCost globalFᶜ globalD y x L := by
  induction h with
  | @edge x y hs hi =>
    rw [← segmentCost_rev globalD x y]
    have hs' : segment ℝ y x⊆globalFᶜ := by rwa [segment_symm]
    exact PolyCost.edge hs' (segmentDensity_integrable globalD_continuous.continuousOn (fun u hu => globalD_pos hu) hs')
  | @trans x y z p q h₁ h₂ hp hq =>
    rw [add_comm]
    exact PolyCost.trans hq hp

#print axioms segmentCost_rev
#print axioms polyCost_rev
#print axioms segmentCost_partial_identity
#print axioms segmentCost_partial
#print axioms relative_segment_cost
end
end HardyPartialPolyCost

end AvkhadievHardyProblem8
