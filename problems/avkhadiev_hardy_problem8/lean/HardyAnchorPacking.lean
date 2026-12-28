module
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetLift
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingBounds

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyRetainedPrisms
open HardyAnchorGeometry HardyAnchorNetGeometry HardyAnchorNetLift HardyGlobalPathLift
namespace HardyAnchorPacking
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev AnchorIndex := Z × List J

def rootIncenter : E := WithLp.toLp 2 ![(0:ℝ),0,-1/2]

def prismCenter (i : AnchorIndex) : E := GE i.1 i.2 rootIncenter
def prismScale (i : AnchorIndex) : ℝ := a^i.2.length
def wordPrism (i : AnchorIndex) : Set E := EG i.1 i.2 '' P
def prismBall (i : AnchorIndex) : Set E := ball (prismCenter i) (prismScale i/2)

theorem prismScale_pos (i : AnchorIndex) : 0 < prismScale i := pow_pos a_pos _

/-- Root box's actual inscribed Euclidean open ball of radius 1/2. -/
theorem root_ball_in_prism : ball rootIncenter (1/2) ⊆ lift P := by
  intro x hx
  rw [lift_eq_preimage]
  apply mem_box.mpr
  intro j
  have hh : dist x rootIncenter < 1/2 := hx
  have hcoord := (PiLp.dist_apply_le x rootIncenter j).trans_lt hh
  rw [Real.dist_eq,abs_lt] at hcoord
  fin_cases j
  · change -(1/2:ℝ) < x 0-0 ∧ x 0-0 < 1/2 at hcoord
    change -1 ≤ x 0 ∧ x 0 ≤ 1
    constructor <;> linarith [hcoord.1,hcoord.2]
  · change -(1/2:ℝ) < x 1-0 ∧ x 1-0 < 1/2 at hcoord
    change -1 ≤ x 1 ∧ x 1 ≤ 1
    constructor <;> linarith [hcoord.1,hcoord.2]
  · change -(1/2:ℝ) < x 2-(-1/2) ∧ x 2-(-1/2) < 1/2 at hcoord
    change -1 ≤ x 2 ∧ x 2 ≤ 0
    constructor <;> linarith [hcoord.1,hcoord.2]

/-- Every actual word image contains its exact open inscribed Euclidean ball
with radius lambda^depth/2. -/
theorem prism_ball_image (i : AnchorIndex) :
    prismBall i = GE i.1 i.2 '' ball rootIncenter (1/2) := by
  ext x
  constructor
  · intro hx
    let u := (GE i.1 i.2).symm x
    have hu : GE i.1 i.2 u = x := (GE _ _).apply_symm_apply _
    have hd : dist x (prismCenter i) < prismScale i/2 := hx
    rw [← hu] at hd
    change dist (GE i.1 i.2 u) (GE i.1 i.2 rootIncenter) < _ at hd
    rw [GE_similarity] at hd
    have hlt : dist u rootIncenter < 1/2 := by
      apply lt_of_mul_lt_mul_left _ (prismScale_pos i).le
      unfold prismScale at hd ⊢
      linarith
    exact ⟨u,hlt,hu⟩
  · rintro ⟨u,hu,rfl⟩
    change dist (GE i.1 i.2 u) (GE i.1 i.2 rootIncenter) < prismScale i/2
    rw [GE_similarity]
    have hh : dist u rootIncenter < 1/2 := hu
    exact (mul_lt_mul_of_pos_left hh (prismScale_pos i)).trans_eq (by unfold prismScale; ring)

theorem prism_ball_subset (i : AnchorIndex) : prismBall i ⊆ wordPrism i := by
  rw [prism_ball_image]
  have he : GE i.1 i.2 '' lift P = wordPrism i := by
    unfold lift wordPrism
    rw [image_image]
    rfl
  rw [← he]
  exact image_mono root_ball_in_prism

/-- Distinct actual word prisms of the same level are disjoint, including
distinct period copies. This uses the exact Euclidean IFS first-divergence
gap and the periodic separation lemma. -/
theorem word_prism_disjoint (i j : AnchorIndex) (hne : i ≠ j)
    (hlen : i.2.length=j.2.length) : Disjoint (wordPrism i) (wordPrism j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,he⟩ ⟨v,hv,he'⟩
  have hX : G i.1 i.2 u = G j.1 j.2 v := by
    have hh := congrArg (WithLp.ofLp : E → V) (he.trans he'.symm)
    exact hh
  by_cases hz : i.1=j.1
  · have hw : i.2 ≠ j.2 := fun h => hne (Prod.ext hz h)
    have hgap := same_level_gap i.2 j.2 hlen hw u v hu hv
    have hW : W i.2 u = W j.2 v := by
      rw [G_apply,G_apply,hz] at hX
      exact add_left_cancel hX
    rw [hW] at hgap
    have hz0 : euclideanDist (W j.2 v) (W j.2 v)=0 := by
      rw [euclideanDist_eq_PiL2,dist_self]
    rw [hz0] at hgap
    exact (not_le_of_gt (mul_pos (by linarith [gamma_pos]) (pow_pos a_pos _))) hgap
  · have hgap := normalized_other_period_gap i.1 j.1 hz i.2 j.2 u v hu hv
    rw [← hX,(G _ _).symm_apply_apply,euclideanDist_eq_PiL2,dist_self] at hgap
    have hpos : 0 < T-4 := by unfold T; norm_num
    exact (not_le_of_gt hpos) hgap

theorem prism_ball_disjoint (i j : AnchorIndex) (hne : i ≠ j)
    (hlen : i.2.length=j.2.length) : Disjoint (prismBall i) (prismBall j) :=
  (word_prism_disjoint i j hne hlen).mono (prism_ball_subset i) (prism_ball_subset j)

/-- Any point in an actual word prism lies at most (H+2)*scale away from
the corresponding anchor; the same bound therefore applies to its ball. -/
theorem word_prism_anchor_dist (i : AnchorIndex) {y : E} (hy : y ∈ wordPrism i) :
    dist y (anchor i.1 i.2) ≤ (H+2)*prismScale i := by
  obtain ⟨p,hp,rfl⟩ := hy
  change dist (WithLp.toLp 2 (G i.1 i.2 p) : E) (WithLp.toLp 2 (G i.1 i.2 o)) ≤ _
  rw [← euclideanDist_eq_PiL2,G_similarity]
  have hroot := root_euclidean_radius p hp
  have htri := euclidean_triangle p 0 o
  rw [euclidean_symm 0 o,o_norm] at htri
  have hbound : euclideanDist p o ≤ H+2 := by linarith
  unfold prismScale
  exact (mul_le_mul_of_nonneg_left hbound (pow_nonneg a_pos.le _)).trans_eq (by ring)

/-- The anchor displacement bound and lower anchor clearance imply that
the entire associated prism lies in the large packing ball of radius
3 d(x) exp(R). Strict containment uses d(x)>0. -/
theorem word_prism_in_packing_ball (i : AnchorIndex) (x : E) (D R : ℝ)
    (hD : 0 < D)
    (hdisp : dist (anchor i.1 i.2) x ≤ D*(Real.exp R-1))
    (hscale : H*prismScale i ≤ D*Real.exp R) :
    wordPrism i ⊆ ball x (3*D*Real.exp R) := by
  intro y hy
  have hd := word_prism_anchor_dist i hy
  have htri := dist_triangle y (anchor i.1 i.2) x
  have hH : (2:ℝ) ≤ H := by unfold H; norm_num
  have hmul := mul_le_mul_of_nonneg_right hH (prismScale_pos i).le
  change dist y x < 3*D*Real.exp R
  nlinarith [hd,htri,hdisp,hscale,hmul]

theorem prism_ball_in_packing_ball (i : AnchorIndex) (x : E) (D R : ℝ)
    (hD : 0 < D)
    (hdisp : dist (anchor i.1 i.2) x ≤ D*(Real.exp R-1))
    (hscale : H*prismScale i ≤ D*Real.exp R) :
    prismBall i ⊆ ball x (3*D*Real.exp R) :=
  (prism_ball_subset i).trans (word_prism_in_packing_ball i x D R hD hdisp hscale)

/-- Version requiring only the weaker strict endpoint radius bound
dist(anchor,x)<D exp(R), as supplied directly by polyBall_bounds. -/
theorem prism_ball_in_packing_ball_weak (i : AnchorIndex) (x : E) (D R : ℝ)
    (hdisp : dist (anchor i.1 i.2) x < D*Real.exp R)
    (hscale : H*prismScale i ≤ D*Real.exp R) :
    prismBall i ⊆ ball x (3*D*Real.exp R) := by
  intro y hy
  have hd := word_prism_anchor_dist i (prism_ball_subset i hy)
  have htri := dist_triangle y (anchor i.1 i.2) x
  have hH : (2:ℝ) ≤ H := by unfold H; norm_num
  have hmul := mul_le_mul_of_nonneg_right hH (prismScale_pos i).le
  change dist y x < 3*D*Real.exp R
  nlinarith [hd,htri,hdisp,hscale,hmul]

/-- Actual anchor lower and upper clearance in the notation used for packing. -/
theorem anchor_scale_clearance (i : AnchorIndex) :
    H*prismScale i ≤ globalD (anchor i.1 i.2) ∧
      globalD (anchor i.1 i.2) ≤ (H+3)*prismScale i := by
  exact actual_anchor_clearance HardyBranchingCertificate.literal_retained_nonempty i.1 i.2

def logScale : ℝ := Real.log (1/a)

theorem logScale_gt_one : 1 < logScale := by
  change 1 < Real.log (1/HardyBranchingCertificate.lambda)
  rw [HardyBranchingBounds.lambda_log]
  linarith [HardyBranchingBounds.log_two_ge]

theorem scale_eq_exp (n : ℕ) : Real.exp (-logScale*(n:ℝ)) = a^n := by
  unfold logScale
  rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (div_pos zero_lt_one a_pos)]
  simp

theorem prism_scale_eq_exp (i : AnchorIndex) :
    Real.exp (-logScale*(i.2.length:ℝ)) = prismScale i := scale_eq_exp _

theorem prism_ball_disjoint_exp (i j : AnchorIndex) (hne : i ≠ j)
    (hlen : i.2.length=j.2.length) :
    Disjoint (ball (prismCenter i) (Real.exp (-logScale*(i.2.length:ℝ))/2))
      (ball (prismCenter j) (Real.exp (-logScale*(j.2.length:ℝ))/2)) := by
  rw [prism_scale_eq_exp,prism_scale_eq_exp]
  exact prism_ball_disjoint i j hne hlen

theorem prism_ball_in_packing_ball_exp (i : AnchorIndex) (x : E) (D R : ℝ)
    (hdisp : dist (anchor i.1 i.2) x < D*Real.exp R)
    (hscale : H*Real.exp (-logScale*(i.2.length:ℝ)) ≤ D*Real.exp R) :
    ball (prismCenter i) (Real.exp (-logScale*(i.2.length:ℝ))/2) ⊆ ball x (3*D*Real.exp R) := by
  rw [prism_scale_eq_exp] at hscale ⊢
  exact prism_ball_in_packing_ball_weak i x D R hdisp hscale

#print axioms logScale_gt_one
#print axioms scale_eq_exp
#print axioms prism_ball_disjoint_exp
#print axioms prism_ball_in_packing_ball_exp
#print axioms root_ball_in_prism
#print axioms prism_ball_image
#print axioms prism_ball_subset
#print axioms word_prism_disjoint
#print axioms prism_ball_disjoint
#print axioms word_prism_anchor_dist
#print axioms word_prism_in_packing_ball
#print axioms prism_ball_in_packing_ball
#print axioms prism_ball_in_packing_ball_weak
#print axioms anchor_scale_clearance
end
end HardyAnchorPacking

end AvkhadievHardyProblem8
