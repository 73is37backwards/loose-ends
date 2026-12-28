module
public import problems.avkhadiev_hardy_problem8.lean.HardyActualAnchorIndex
public import problems.avkhadiev_hardy_problem8.lean.HardyPolyCostTransport
public import problems.avkhadiev_hardy_problem8.lean.HardyLiteralPathLift
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorNetRoute
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory Filter Function Topology
open scoped ENNReal NNReal ContDiff Topology
namespace HardyActualTransport
noncomputable section
open Classical HardyGlobalPathLift HardyObstacleDetour HardyActualQHBalls HardyPartialPolyCost
open HardyEffectiveSourceWeights HardyEffectiveSourcePaths HardyEffectivePathData HardyEffectiveFinal
open HardyActualAnchorIndex HardyPolyCostTransport HardyBranchingCertificate HardyBranchingBounds
abbrev E := HardyEffectiveSourceWeights.E3
abbrev J := HardyAnchorGeometry.J
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def cover (i : ℕ) : Set E := openPolyBall (anchorN i) (D+1)
def edgeBall (i : ℕ) : Set E := openPolyBall (anchorN i) 181
def coverBall (i : ℕ) : Set E := openPolyBall (anchorN i) (D+3)

theorem ball_sub (x : E) (R : ℝ) : openPolyBall x R ⊆ globalFᶜ := by
  intro z hz
  exact (polyBall_bounds (openPolyBall_subset hz)).2.1

theorem cover_eq : (⋃ i, cover i) = globalFᶜ := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ball_sub _ _ hi
  · intro x hx
    obtain ⟨z,w,L,hL,hpath⟩ := HardyAnchorNetRoute.actual_covering_net x hx
    let i := enum.symm (z,w)
    have hi : enum i = (z,w) := enum.apply_symm_apply _
    have ha : anchorN i=anchor z w := by unfold anchorN; rw [hi]
    refine mem_iUnion.mpr ⟨i,L,?_,?_⟩
    · change L<D at hL
      exact hL.trans (lt_add_of_pos_right _ zero_lt_one)
    · rw [ha]
      exact polyCost_rev hpath

theorem weighted_ball_identity (x : E) (R : ℝ) :
    HardySmoothingNorm.weightedMeasure globalF (openPolyBall x R) =
      ∫⁻ y in openPolyBall x R, ENNReal.ofReal ((globalD y)⁻¹^2) := by
  unfold HardySmoothingNorm.weightedMeasure
  rw [withDensity_apply _ (openPolyBall_measurable x R),
      Measure.restrict_restrict_of_subset (ball_sub x R)]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal ((globalD y)^(-2:ℝ))=_
  rw [Real.rpow_neg (show 0 ≤ globalD y from infDist_nonneg), show (globalD y)^(2:ℝ) = (globalD y)^(2:ℕ) by norm_num,inv_pow]

theorem cover_volume (i : ℕ) :
    HardySmoothingNorm.weightedMeasure globalF (cover i) ≤ ENNReal.ofReal coverK*ENNReal.ofReal (scale i) := by
  unfold cover
  rw [weighted_ball_identity]
  have h := openPolyBall_weighted_volume (enum i).1 (enum i).2 (D+1)
    (by linarith [HardyEffectiveTransportConstants.D_large])
  change _ ≤ ENNReal.ofReal (Real.exp (6*(D+1)))*ENNReal.ofReal (scale i)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
  exact h

theorem actual_child_path (i : ℕ) (j : J) :
    ∃ L≤siteCost j, PolyCost globalFᶜ globalD (anchorN i) (anchorN (child (i,j))) L := by
  unfold anchorN
  rw [child_enum]
  exact HardyLiteralPathLift.literal_child_path (enum i).1 (enum i).2 j

theorem actual_edge_transport (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u)
    (hs : tsupport u ⊆ globalFᶜ) (p : ℝ) (hp : 1 ≤ p) (i : ℕ) (j : J) :
    |HardySmoothingError.smoothed globalF alpha u (anchorN i)-
      HardySmoothingError.smoothed globalF alpha u (anchorN (child (i,j)))| ≤
      A*siteCost j*((edgeK/scale i)*∫ z in edgeBall i, power globalF u p z
        ∂HardySmoothingNorm.weightedMeasure globalF)^(1/p) := by
  obtain ⟨L,hL,hpath⟩ := actual_child_path i j
  have hL0 := (polyCost_endpoints hpath).2.2
  have hLup := (cost_bounds j).2
  have hclear : scale i≤globalD (anchorN i) :=
    (show scale i≤HardyAnchorGeometry.H*scale i by
      exact le_mul_of_one_le_left (scale_pos i).le (by norm_num [HardyAnchorGeometry.H])).trans (HardyActualAnchorIndex.anchor_clearance i).1
  have hh := poly_transport_ball u hu hcomp hs p hp hpath (scale i) 181 (scale_pos i) hclear (by linarith)
  let J := ∫ z in edgeBall i, power globalF u p z ∂HardySmoothingNorm.weightedMeasure globalF
  have hJ : 0 ≤ J := integral_nonneg (power_nonneg globalF u p)
  have hc : C*Real.exp L/scale i ≤ edgeK/scale i :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hL.trans hLup)) C_nonneg) (scale_pos i).le
  have h0 : 0 ≤ (C*Real.exp L/scale i)*J :=
    mul_nonneg (div_nonneg (mul_nonneg C_nonneg (Real.exp_pos _).le) (scale_pos i).le) hJ
  have hr := Real.rpow_le_rpow h0 (mul_le_mul_of_nonneg_right hc hJ) (by positivity : 0≤1/p)
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hL A_nonneg) hr (Real.rpow_nonneg h0 _)
    (mul_nonneg A_nonneg (cost_bounds j).1))

theorem actual_cover_transport (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u)
    (hs : tsupport u ⊆ globalFᶜ) (p : ℝ) (hp : 1 ≤ p) (i : ℕ) (x : E) (hx : x∈cover i) :
    |HardySmoothingError.smoothed globalF alpha u x-
      HardySmoothingError.smoothed globalF alpha u (anchorN i)| ≤
      A*(D+1)*((coverJ/scale i)*∫ z in coverBall i, power globalF u p z
        ∂HardySmoothingNorm.weightedMeasure globalF)^(1/p) := by
  obtain ⟨L,hL,hpath⟩ := hx
  have hL0 := (polyCost_endpoints hpath).2.2
  have hclear : scale i≤globalD (anchorN i) :=
    (show scale i≤HardyAnchorGeometry.H*scale i by
      exact le_mul_of_one_le_left (scale_pos i).le (by norm_num [HardyAnchorGeometry.H])).trans (HardyActualAnchorIndex.anchor_clearance i).1
  have hh := poly_transport_ball u hu hcomp hs p hp hpath (scale i) (D+3) (scale_pos i) hclear (by linarith)
  rw [abs_sub_comm] at hh
  let J := ∫ z in coverBall i, power globalF u p z ∂HardySmoothingNorm.weightedMeasure globalF
  have hJ : 0 ≤ J := integral_nonneg (power_nonneg globalF u p)
  have hc : C*Real.exp L/scale i ≤ coverJ/scale i :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.le) C_nonneg) (scale_pos i).le
  have h0 : 0 ≤ (C*Real.exp L/scale i)*J :=
    mul_nonneg (div_nonneg (mul_nonneg C_nonneg (Real.exp_pos _).le) (scale_pos i).le) hJ
  have hr := Real.rpow_le_rpow h0 (mul_le_mul_of_nonneg_right hc hJ) (by positivity : 0≤1/p)
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hL.le A_nonneg) hr (Real.rpow_nonneg h0 _)
    (mul_nonneg A_nonneg (by linarith [HardyEffectiveTransportConstants.D_large])))

#print axioms ball_sub
#print axioms cover_eq
#print axioms weighted_ball_identity
#print axioms cover_volume
#print axioms actual_child_path
#print axioms actual_edge_transport
#print axioms actual_cover_transport
end
end HardyActualTransport

end AvkhadievHardyProblem8
