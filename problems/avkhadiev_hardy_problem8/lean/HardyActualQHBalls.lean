module
public import problems.avkhadiev_hardy_problem8.lean.HardyGlobalPathLift
public import problems.avkhadiev_hardy_problem8.lean.HardyQHPath
public import problems.avkhadiev_hardy_problem8.lean.HardyQuantitativeOverlap
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetLift
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingBounds
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal BigOperators
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyAnchorGeometry HardyGlobalPathLift
namespace HardyActualQHBalls
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 300000

abbrev E := EuclideanSpace ℝ (Fin 3)

theorem segment_endpoint (x y : E) (hseg : segment ℝ x y⊆globalFᶜ) :
    let k := segmentCost globalD x y
    globalD x*Real.exp (-k)≤globalD y ∧
    globalD y≤globalD x*Real.exp k ∧
    dist y x≤globalD x*(Real.exp k-1) := by
  let γ : ℝ → E := AffineMap.lineMap x y
  have hc : ContDiff ℝ 1 γ := by
    change ContDiff ℝ 1 (fun t : ℝ => AffineMap.lineMap x y t)
    simp_rw [AffineMap.lineMap_apply_module']
    fun_prop
  have hAC := (hc.contDiffOn : ContDiffOn ℝ 1 γ (uIcc 0 1)).absolutelyContinuousOnInterval
  have hder (t : ℝ) : HasDerivAt γ (y-x) t := AffineMap.hasDerivAt_lineMap
  have hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), DifferentiableAt ℝ γ t :=
    ae_of_all _ (fun t => (hder t).differentiableAt)
  have he : (fun t => ‖deriv γ t‖) = fun _ => dist x y := by
    funext t
    rw [(hder t).deriv,dist_eq_norm,norm_sub_rev]
  have hi : IntervalIntegrable (fun t => ‖deriv γ t‖) volume 0 1 := by rw [he]; exact continuous_const.intervalIntegrable _ _
  have havoid : ∀ t∈Icc (0:ℝ) 1, γ t∉globalF := fun t ht => hseg (lineMap_mem_segment ℝ x y ht)
  have hh := HardyQHPath.qh_complement_curve_bounds globalF globalF_closed globalF_ne γ zero_le_one hAC hd hi havoid
  dsimp only at hh ⊢
  have hγ0 : γ 0=x := AffineMap.lineMap_apply_zero _ _
  have hγ1 : γ 1=y := AffineMap.lineMap_apply_one _ _
  have hk : HardyQHPath.qhLength (fun t => infDist (γ t) globalF) (fun t => ‖deriv γ t‖) 0 1 =
      segmentCost globalD x y := by
    unfold HardyQHPath.qhLength HardyQHPath.qhDensity segmentCost segmentDensity
    rw [he]
    rfl
  rw [hγ0,hγ1,hk] at hh
  exact hh

/-- Exact endpoints and nonnegativity for each finite polygonal path. -/
theorem polyCost_endpoints {x y : E} {L : ℝ} (h : PolyCost globalFᶜ globalD x y L) :
    x∈globalFᶜ ∧ y∈globalFᶜ ∧ 0≤L := by
  induction h with
  | edge hseg _ =>
    exact ⟨hseg (left_mem_segment ℝ _ _),hseg (right_mem_segment ℝ _ _),
      segmentCost_nonneg (fun _ hz => globalD_pos hz) hseg⟩
  | trans p q hp hq =>
    exact ⟨hp.1,hq.2.1,add_nonneg hp.2.2 hq.2.2⟩

/-- Entire concatenation arithmetic independent of the actual distance function.
Keeping it scalar prevents unfolding the defining fractal during type checking. -/
theorem scalar_chain (dx dy dz dxy dyz dxz p q : ℝ)
    (hp : dx*Real.exp (-p)≤dy ∧ dy≤dx*Real.exp p ∧ dxy≤dx*(Real.exp p-1))
    (hq : dy*Real.exp (-q)≤dz ∧ dz≤dy*Real.exp q ∧ dyz≤dy*(Real.exp q-1))
    (htri : dxz≤dyz+dxy) (hq0 : 0≤q) :
    dx*Real.exp (-(p+q))≤dz ∧ dz≤dx*Real.exp (p+q) ∧ dxz≤dx*(Real.exp (p+q)-1) := by
  have hexpq : 0≤Real.exp q-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hq0)
  refine ⟨?_,?_,?_⟩
  · calc
      _ = (dx*Real.exp (-p))*Real.exp (-q) := by rw [neg_add,Real.exp_add]; ring
      _ ≤ dy*Real.exp (-q) := mul_le_mul_of_nonneg_right hp.1 (by positivity)
      _ ≤ _ := hq.1
  · calc
      _ ≤ dy*Real.exp q := hq.2.1
      _ ≤ (dx*Real.exp p)*Real.exp q := mul_le_mul_of_nonneg_right hp.2.1 (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  · calc
      _ ≤ dyz+dxy := htri
      _ ≤ dy*(Real.exp q-1)+dx*(Real.exp p-1) := add_le_add hq.2.2 hp.2.2
      _ ≤ (dx*Real.exp p)*(Real.exp q-1)+dx*(Real.exp p-1) :=
        by
          have hmul : dy*(Real.exp q-1)≤(dx*Real.exp p)*(Real.exp q-1) :=
            mul_le_mul_of_nonneg_right hp.2.1 hexpq
          linarith only [hmul]
      _ = _ := by rw [Real.exp_add]; ring

/-- Concatenation preserves the exact exponential clearance and displacement
bounds. No assumption about a minimizing quasihyperbolic geodesic. -/
theorem polyCost_endpoint_bounds {x y : E} {L : ℝ} (h : PolyCost globalFᶜ globalD x y L) :
    globalD x*Real.exp (-L)≤globalD y ∧
    globalD y≤globalD x*Real.exp L ∧
    dist y x≤globalD x*(Real.exp L-1) := by
  induction h with
  | edge hseg _ => exact segment_endpoint _ _ hseg
  | @trans x y z p q h₁ h₂ hp hq =>
    exact scalar_chain (globalD x) (globalD y) (globalD z) (dist y x) (dist z y) (dist z x)
      p q hp hq (dist_triangle z y x) (polyCost_endpoints h₂).2.2

/-- The strict radius ball is open; non-strict certificates at radius R fit
inside this ball at any R+ε. -/
def openPolyBall (x : E) (R : ℝ) : Set E :=
  {y | ∃ L<R, PolyCost globalFᶜ globalD x y L}

theorem polyBall_subset_open {x : E} {R R' : ℝ} (h : R<R') :
    polyBall x R⊆openPolyBall x R' := by
  rintro y ⟨L,hL,hp⟩
  exact ⟨L,hL.trans_lt h,hp⟩

theorem openPolyBall_subset {x : E} {R : ℝ} :
    openPolyBall x R⊆polyBall x R := by
  rintro y ⟨L,hL,hp⟩
  exact ⟨L,hL.le,hp⟩

theorem openPolyBall_isOpen (x : E) (R : ℝ) : IsOpen (openPolyBall x R) := by
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨L,hL,hpath⟩ := hy
  have hy' := (polyCost_endpoints hpath).2.1
  have hd := globalD_pos hy'
  let r := min (globalD y/2) ((R-L)*globalD y/4)
  have hr : 0<r := lt_min (by positivity) (by positivity : 0<(R-L)*_ /4)
  refine ⟨r,hr,?_⟩
  intro z hz
  have hdist : dist z y<r := hz
  have hzhalf := hdist.trans_le (min_le_left _ _)
  have hsegBall : segment ℝ y z ⊆ ball y (globalD y/2) :=
    (convex_ball y _).segment_subset (mem_ball_self (by positivity)) hzhalf
  have havoid : ball y (globalD y/2)⊆globalFᶜ :=
    (ball_subset_ball (by change globalD y/2≤globalD y; linarith)).trans ball_infDist_subset_compl
  have hseg := hsegBall.trans havoid
  have hclear : ∀ u∈segment ℝ y z, globalD y/2≤globalD u := by
    intro u hu
    have hh := (lipschitz_infDist_pt globalF).dist_le_mul u y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    change |globalD u-globalD y|≤dist u y at hh
    have hd' : dist u y<globalD y/2 := hsegBall hu
    linarith [(abs_le.mp hh).1]
  have hc := segmentCost_le_of_clearance globalD_continuous.continuousOn
    (fun u hu => globalD_pos hu) hseg (by positivity : 0<globalD y/2) hclear
  have hsmall : dist y z/(globalD y/2)<R-L := by
    rw [dist_comm]
    apply (div_lt_iff₀ (by positivity : 0<globalD y/2)).2
    have hh := hdist.trans_le (min_le_right _ _)
    have hprod : 0<(R-L)*globalD y := mul_pos (sub_pos.mpr hL) hd
    linarith
  have hedge : PolyCost globalFᶜ globalD y z (segmentCost globalD y z) :=
    PolyCost.edge hseg (segmentDensity_integrable globalD_continuous.continuousOn (fun u hu => globalD_pos hu) hseg)
  exact ⟨L+segmentCost globalD y z,by linarith [hc.trans_lt hsmall],PolyCost.trans hpath hedge⟩

theorem openPolyBall_measurable (x : E) (R : ℝ) : MeasurableSet (openPolyBall x R) :=
  (openPolyBall_isOpen x R).measurableSet

/-- Every path ball, even with a non-strict cost threshold, satisfies the exact
clearance and Euclidean-distance estimates. -/
theorem polyBall_bounds {x y : E} {R : ℝ} (hy : y∈polyBall x R) :
    x∈globalFᶜ ∧ y∈globalFᶜ ∧
    globalD x*Real.exp (-R)≤globalD y ∧
    globalD y≤globalD x*Real.exp R ∧
    dist y x<globalD x*Real.exp R := by
  obtain ⟨L,hL,hpath⟩ := hy
  obtain ⟨hx,hy,hL0⟩ := polyCost_endpoints hpath
  have hd := globalD_pos hx
  obtain ⟨hlo,hhi,hdist⟩ := polyCost_endpoint_bounds hpath
  refine ⟨hx,hy,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hL)) hd.le).trans hlo
  · exact hhi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) hd.le)
  · have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) hd.le
    linarith [mul_sub (globalD x) (Real.exp L) 1]

theorem anchor_clearance (z : Z) (w : List J) :
    H*a^w.length≤globalD (anchor z w) ∧ globalD (anchor z w)≤(H+3)*a^w.length :=
  actual_anchor_clearance HardyBranchingCertificate.literal_retained_nonempty z w

theorem anchor_positive (z : Z) (w : List J) : 0<globalD (anchor z w) :=
  (mul_pos H_pos (pow_pos a_pos _)).trans_le (anchor_clearance z w).1

/-- Actual weighted volume bound for the open polygonal quasihyperbolic ball.
The same numerical bound holds for the non-strict ball's lower integral. -/
theorem polyBall_weighted_volume (z : Z) (w : List J) (R : ℝ) (hR : 180≤R) :
    (∫⁻ x in polyBall (anchor z w) R, ENNReal.ofReal ((globalD x)⁻¹^2)) ≤
      ENNReal.ofReal (a^w.length*Real.exp (6*R)) := by
  apply HardyQuantitativeOverlap.weighted_anchor_ball _ _ _ _ _ _
    (anchor_positive z w) (pow_pos a_pos _) hR
  · simpa only [H,show (2:ℝ)^12+3=4099 by norm_num] using (anchor_clearance z w).2
  · intro x hx
    exact (polyBall_bounds hx).2.2.2.2
  · intro x hx
    exact (polyBall_bounds hx).2.2.1

theorem openPolyBall_weighted_volume (z : Z) (w : List J) (R : ℝ) (hR : 180≤R) :
    (∫⁻ x in openPolyBall (anchor z w) R, ENNReal.ofReal ((globalD x)⁻¹^2)) ≤
      ENNReal.ofReal (a^w.length*Real.exp (6*R)) :=
  (lintegral_mono_set openPolyBall_subset).trans (polyBall_weighted_volume z w R hR)

#print axioms segment_endpoint
#print axioms polyCost_endpoint_bounds
#print axioms openPolyBall_isOpen
#print axioms polyBall_bounds
#print axioms polyBall_weighted_volume
#print axioms openPolyBall_weighted_volume
end
end HardyActualQHBalls

end AvkhadievHardyProblem8
