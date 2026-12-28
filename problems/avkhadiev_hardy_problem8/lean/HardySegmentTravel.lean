module
public import problems.avkhadiev_hardy_problem8.lean.HardyConvexTravel
public import problems.avkhadiev_hardy_problem8.lean.HardyObstacleDetour
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory intervalIntegral
set_option maxRecDepth 3000
namespace HardySegmentTravel
noncomputable section

/-- An inscribed open ball yields the same lower bound on distance to the
nonempty complement, without an equality assumption. -/
theorem clearance_of_ball {E : Type*} [MetricSpace E] {F : Set E}
    (hF : F.Nonempty) {x : E} {r : ℝ} (hb : ball x r ⊆ Fᶜ) :
    r≤ Metric.infDist x F := by
  apply (le_infDist hF).2
  intro y hy
  by_contra! h
  have hh := hb (show y∈ball x r from by simpa [mem_ball,dist_comm] using h)
  exact hh hy

/-- The actual quasihyperbolic cost along the segment joining inscribed balls
of different radii in a convex subset of the complement. -/
theorem convex_ball_segment_cost {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F U : Set E} (hF : F.Nonempty) (hFc : IsClosed F)
    (hU : Convex ℝ U) (hsub : U⊆Fᶜ) {x y : E} {a b : ℝ}
    (hb : 0<b) (hab : b<a)
    (hx : ball x a⊆U) (hy : ball y b⊆U) :
    segment ℝ x y ⊆ Fᶜ ∧
    HardyObstacleDetour.segmentCost (fun z=>infDist z F) x y ≤
       dist x y * (Real.log (a/b)/(a-b)) := by
  have ha := hb.trans hab
  have hseg : segment ℝ x y⊆Fᶜ :=
    (hU.segment_subset (hx (mem_ball_self ha)) (hy (mem_ball_self hb))).trans hsub
  have hclear (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (1-t)*a+t*b≤ Metric.infDist (AffineMap.lineMap x y t) F := by
    rw [AffineMap.lineMap_apply_module]
    exact clearance_of_ball hF ((HardyConvexTravel.interpolated_ball hU ha hb ht.1 ht.2 hx hy).trans hsub)
  have hi := HardyObstacleDetour.segmentDensity_integrable
    ((Metric.lipschitz_infDist_pt F).continuous.continuousOn : ContinuousOn (fun z=>infDist z F) Fᶜ)
    (fun z hz => (hFc.notMem_iff_infDist_pos hF).mp hz) hseg
  have hcont : Continuous (fun t : ℝ => (1-t)*a+t*b) := by fun_prop
  have hi' : IntervalIntegrable (fun t : ℝ => dist x y * ((1-t)*a+t*b)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply hcont.continuousOn.inv₀
    intro t ht
    exact (HardyConvexTravel.affine_radius_pos ha hb
      (by simpa only [uIcc_of_le zero_le_one] using ht)).ne'
  refine ⟨hseg,?_⟩
  unfold HardyObstacleDetour.segmentCost
  calc
    _ ≤ ∫ t in (0:ℝ)..1, dist x y*((1-t)*a+t*b)⁻¹ := by
      apply integral_mono_on zero_le_one hi hi'
      intro t ht
      unfold HardyObstacleDetour.segmentDensity
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀
        (HardyConvexTravel.affine_radius_pos ha hb ht) (hclear t ht)) dist_nonneg
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,HardyConvexTravel.affine_inverse_integral hb hab]

/-- Tangential displacement inflation bound used on the rational spherical facets. -/
theorem facet_inflation (b β v : ℝ) (hb : b=(2:ℝ)^(-244:ℤ))
    (hβ : β=0 ∨ β=1/64) (hv : |v|≤4*(2:ℝ)^(-22:ℤ)) :
    (Real.sqrt ((1-β-b)^2+v^2)/(1-β-b)-1)*Real.log ((1-β)/b) ≤
      (2:ℝ)^(-31:ℤ) := by
  subst b
  have hβ0 : 0≤β := by
    rcases hβ with h|h
    · exact h.symm ▸ (by norm_num : (0:ℝ)≤0)
    · exact h.symm ▸ (by norm_num : (0:ℝ)≤1/64)
  have hβ' : β≤1/64 := by
    rcases hβ with h|h
    · exact h.symm ▸ (by norm_num : (0:ℝ)≤1/64)
    · exact h.symm ▸ (by norm_num : (1/64:ℝ)≤1/64)
  let c := 1-β-(2:ℝ)^(-244:ℤ)
  have hc : 1/2<c := by dsimp [c]; norm_num; linarith
  have hc0 : 0<c := by linarith
  have hsq : Real.sqrt (c^2+v^2) ≤ c+v^2/(2*c) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity,?_⟩
    rw [add_sq]
    have h : 2*c*(v^2/(2*c))=v^2 := by field_simp
    rw [h]
    nlinarith [sq_nonneg (v^2/(2*c))]
  have hinfl : Real.sqrt (c^2+v^2)/c-1≤2*v^2 := by
    have hh := (div_le_div_of_nonneg_right hsq hc0.le)
    have hratio : (c+v^2/(2*c))/c-1=v^2/(2*c^2) := by field_simp; ring
    have hden : 1≤(2*c^2)*2 := by nlinarith
    have hbound : v^2/(2*c^2)≤2*v^2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hden)]
    linarith
  have hlog0 : 0≤Real.log ((1-β)/(2:ℝ)^(-244:ℤ)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (by positivity)).2
    norm_num
    linarith
  have hlog : Real.log ((1-β)/(2:ℝ)^(-244:ℤ))≤256 := by
    calc
      _ ≤ Real.log (1/(2:ℝ)^(-244:ℤ)) := by
        exact Real.log_le_log (div_pos (by linarith) (by positivity)) (div_le_div_of_nonneg_right (by linarith) (by positivity))
      _ = 244*Real.log 2 := by rw [Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_zpow]; norm_num
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]
  have hv2 : v^2≤(4*(2:ℝ)^(-22:ℤ))^2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  change (Real.sqrt (c^2+v^2)/c-1)*Real.log ((1-β)/(2:ℝ)^(-244:ℤ))≤_
  calc
    _ ≤ (2*v^2)*256 := mul_le_mul hinfl hlog hlog0 (by positivity)
    _ ≤ (2*(4*(2:ℝ)^(-22:ℤ))^2)*256 := by gcongr
    _ = _ := by norm_num

end
end HardySegmentTravel
#print axioms HardySegmentTravel.clearance_of_ball
#print axioms HardySegmentTravel.convex_ball_segment_cost
#print axioms HardySegmentTravel.facet_inflation

end AvkhadievHardyProblem8
