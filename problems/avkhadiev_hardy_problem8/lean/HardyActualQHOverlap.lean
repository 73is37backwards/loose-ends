module
public import problems.avkhadiev_hardy_problem8.lean.HardyActualQHBalls
public import problems.avkhadiev_hardy_problem8.lean.HardyPartialPolyCost
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorPacking
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetRoute

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
open HardyObstacleDetour HardyPeriodicAttractor HardyAnchorGeometry HardyGlobalPathLift
open HardyActualQHBalls HardyAnchorPacking
namespace HardyActualQHOverlap
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Index := Z × List J

def ell : ℝ := Real.log (1/a)

theorem ell_gt_one : 1<ell := by
  have he : ell=256*Real.log 2 := HardyBranchingBounds.lambda_log
  rw [he]
  linarith [HardyBranchingBounds.log_two_ge]

theorem scale_exp (i : Index) : Real.exp (-ell*(i.2.length:ℝ))=prismScale i := by
  have he : Real.exp (-ell)=a := by
    unfold ell
    rw [Real.exp_neg,Real.exp_log (by positivity [a_pos])]
    simp
  rw [mul_comm,Real.exp_nat_mul,he]
  rfl

theorem polyBall_reverse {x y : E} {R : ℝ} (h : y∈polyBall x R) :
    x∈polyBall y R := by
  obtain ⟨L,hL,hp⟩ := h
  exact ⟨L,hL,HardyPartialPolyCost.polyCost_rev hp⟩

/-- Exact anchor level window and packing-radius facts for any ball member. -/
theorem packing_member_bounds (i : Index) (x : E) (R : ℝ)
    (hx : x∈polyBall (anchor i.1 i.2) R) :
    globalD x*Real.exp (-R)/4099≤prismScale i ∧
    prismScale i≤globalD x*Real.exp R/4096 ∧
    prismBall i⊆ball x (3*globalD x*Real.exp R) := by
  have hrev := polyBall_bounds (polyBall_reverse hx)
  obtain ⟨hlo,hhi⟩ := anchor_scale_clearance i
  have hlo' : 4096*prismScale i≤globalD (anchor i.1 i.2) := by
    simpa only [H,show (2:ℝ)^12=4096 by norm_num] using hlo
  have hhi' : globalD (anchor i.1 i.2)≤4099*prismScale i := by
    simpa only [H,show (2:ℝ)^12+3=4099 by norm_num] using hhi
  refine ⟨?_,?_,prism_ball_in_packing_ball_weak i x (globalD x) R hrev.2.2.2.2 (hlo.trans hrev.2.2.2.1)⟩
  · exact (div_le_iff₀ (by norm_num : (0:ℝ)<4099)).2 (by
      have hh := hrev.2.2.1.trans hhi'
      linarith)
  · exact (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).2 (by
      have hh := hlo'.trans hrev.2.2.2.1
      linarith)

/-- Uniform multiplicity of the actual non-strict polygonal balls over every
period and every finite word, via exact equal-level Euclidean inball packing. -/
theorem polyBall_overlap (x : E) (R : ℝ) (hR : 180≤R) :
    (∑' i : Index, (polyBall (anchor i.1 i.2) R).indicator (fun _ => (1:ℝ≥0∞)) x) ≤
      ENNReal.ofReal (Real.exp (20*R)) := by
  classical
  by_cases hx : x∈globalFᶜ
  · let P : Index → Prop := fun i => x∈polyBall (anchor i.1 i.2) R
    have hh := HardyQuantitativeOverlap.countable_anchor_overlap
      (fun i : Index => i.2.length) prismCenter x ell (globalD x) R P
      ell_gt_one (globalD_pos hx) hR
      (fun i hi => by
        rw [scale_exp]
        exact ⟨(packing_member_bounds i x R hi).1,(packing_member_bounds i x R hi).2.1⟩)
      (fun i j _ _ hne hdepth => by
        rw [scale_exp,scale_exp]
        exact prism_ball_disjoint i j hne hdepth)
      (fun i hi => by
        rw [scale_exp]
        exact (packing_member_bounds i x R hi).2.2)
    simpa only [P,Set.indicator] using hh
  · have hn (i : Index) : x∉polyBall (anchor i.1 i.2) R :=
      fun hi => hx (polyBall_bounds hi).2.1
    simp [hn]

/-- Open measurable balls use the same path cost, so satisfy the precise
same overlap bound. -/
theorem openPolyBall_overlap (x : E) (R : ℝ) (hR : 180≤R) :
    (∑' i : Index, (openPolyBall (anchor i.1 i.2) R).indicator (fun _ => (1:ℝ≥0∞)) x) ≤
      ENNReal.ofReal (Real.exp (20*R)) := by
  classical
  apply le_trans _ (polyBall_overlap x R hR)
  apply tsum_le_tsum
  intro i
  by_cases hi : x∈openPolyBall (anchor i.1 i.2) R
  · simp [hi,openPolyBall_subset hi]
  · simp [hi]

/-- The actual literal family of open balls of radius D=2^580 covers the
global domain exactly. Path reversal uses the same exact finite cost. -/
theorem openPolyBall_cover :
    (⋃ i : Index, openPolyBall (anchor i.1 i.2) ((2:ℝ)^580))=globalFᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (polyBall_bounds (openPolyBall_subset hi)).2.1
  · intro hx
    obtain ⟨z,w,L,hL,hpath⟩ := HardyAnchorNetRoute.actual_covering_net x hx
    exact mem_iUnion.mpr ⟨(z,w),L,hL,HardyPartialPolyCost.polyCost_rev hpath⟩

/-- A relative half-clearance displacement around any prefix path point remains
within one additional unit of polygonal quasihyperbolic cost. -/
theorem relative_ball_in_openPolyBall {x y : E} {L R : ℝ}
    (hpath : PolyCost globalFᶜ globalD x y L) (hL : L+1≤R) :
    ball y (globalD y/2)⊆openPolyBall x R := by
  intro u hu
  have hdist : dist y u<globalD y/2 := by rw [dist_comm]; exact hu
  obtain ⟨hc,hp⟩ := HardyPartialPolyCost.relative_segment_cost y u (polyCost_endpoints hpath).2.1 hdist
  exact ⟨L+segmentCost globalD y u,by linarith,PolyCost.trans hpath hp⟩

#print axioms scale_exp
#print axioms packing_member_bounds
#print axioms polyBall_overlap
#print axioms openPolyBall_overlap
#print axioms openPolyBall_cover
#print axioms relative_ball_in_openPolyBall
end
end HardyActualQHOverlap

end AvkhadievHardyProblem8
