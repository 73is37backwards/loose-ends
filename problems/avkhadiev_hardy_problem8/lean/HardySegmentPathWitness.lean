module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourcePaths
public import problems.avkhadiev_hardy_problem8.lean.HardyObstacleDetour
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory Filter Function Topology intervalIntegral AffineMap
open scoped ENNReal NNReal
namespace HardySegmentPathWitness
noncomputable section
open HardyEffectiveSourcePaths HardyObstacleDetour
abbrev E := HardyEffectiveSourceWeights.E3

def clamp (t : ℝ) : ℝ := min (max t 0) 1

theorem clamp_eq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : clamp t=t := by
  unfold clamp
  rw [max_eq_left ht.1,min_eq_left ht.2]

theorem clamp_lip : LipschitzWith 1 clamp :=
  (LipschitzWith.id.max_const (0:ℝ)).min_const 1

def curve (x y : E) (t : ℝ) : E := lineMap x y (clamp t)

theorem curve_lipschitz (x y : E) : LipschitzWith (nndist x y) (curve x y) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro t s
  rw [curve,curve,dist_lineMap_lineMap]
  have hh := clamp_lip.dist_le_mul t s
  simp only [NNReal.coe_one,one_mul] at hh
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hh (dist_nonneg : 0 ≤ dist x y)

theorem curve_deriv (x y : E) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    deriv (curve x y) t = y-x := by
  have hh : HasDerivAt (curve x y) (y-x) t := by
    apply (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact congrArg (lineMap x y) (clamp_eq s ⟨hs.1.le,hs.2.le⟩)
  exact hh.deriv

theorem curve_qhCost (d : E → ℝ) (x y : E) :
    HardyQHPath.qhLength (fun t => d (curve x y t)) (fun t => ‖deriv (curve x y) t‖) 0 1 =
      segmentCost d x y := by
  unfold HardyQHPath.qhLength HardyQHPath.qhDensity segmentCost
  apply integral_congr_Ioo_of_le zero_le_one
  intro t ht
  change ‖deriv (curve x y) t‖ / d (curve x y t) = segmentDensity d x y t
  rw [curve_deriv x y t ht,curve,clamp_eq t ⟨ht.1.le,ht.2.le⟩,segmentDensity,← dist_eq_norm,dist_comm]

theorem segmentWitness (F B : Set E) (x y : E) (hseg : segment ℝ x y ⊆ Fᶜ)
    (hballs : ∀ z ∈ segment ℝ x y, closedBall z (HardyEffectiveFinal.alpha*infDist z F) ⊆ B) :
    Nonempty (PathWitness F B x y (segmentCost (fun z => infDist z F) x y)) := by
  refine ⟨⟨curve x y,nndist x y,curve_lipschitz x y,?_,?_,?_,?_,?_⟩⟩
  · simp [curve,clamp]
  · simp [curve,clamp]
  · intro t ht
    rw [curve,clamp_eq t ht]
    exact hseg (lineMap_mem_segment ℝ x y ht)
  · exact (curve_qhCost (fun z => infDist z F) x y).le
  · intro t ht
    rw [curve,clamp_eq t ht]
    exact hballs _ (lineMap_mem_segment ℝ x y ht)

#print axioms clamp_lip
#print axioms curve_lipschitz
#print axioms curve_deriv
#print axioms curve_qhCost
#print axioms segmentWitness
end
end HardySegmentPathWitness

end AvkhadievHardyProblem8
