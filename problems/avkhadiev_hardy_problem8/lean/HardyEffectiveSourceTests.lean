module
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceWeights
public import problems.avkhadiev_hardy_problem8.lean.HardyMovingPathC1
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set MeasureTheory Filter Function Metric
open scoped ENNReal NNReal ContDiff Topology
namespace HardyEffectiveSourceTests
noncomputable section
open Classical HardyEffectiveSourceWeights
open HardySmoothingError HardySmoothingNorm HardyGlobalPathComplete
abbrev E := HardyEffectiveSourceWeights.E3

/-- Global Lipschitz test bound, obtained from its compact C¹ support. -/
theorem c1_compact_lipschitz (u : E → ℝ) (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) :
    ∃ C : ℝ≥0, LipschitzWith C u := by
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn (hu.continuous_fderiv (by simp)).continuousOn
  let K := Real.toNNReal (max C 0)
  have hK : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨K, ?_⟩
  apply lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by simp))
  intro x
  change ‖fderiv ℝ u x‖ ≤ (K:ℝ)
  rw [Real.coe_toNNReal _ hK]
  by_cases hx : x ∈ tsupport u
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [fderiv_of_notMem_tsupport ℝ hx,norm_zero]
    exact hK

/-- Nonzero averaged value has a witness in the controlled ball. -/
theorem smoothed_witness (F : Set E) (u : E → ℝ) (x : E)
    (h : smoothed F alpha u x ≠ 0) :
    ∃ y ∈ tsupport u, dist x y ≤ alpha*infDist x F := by
  by_contra! hnone
  have hz : ∀ᵐ ξ ∂HardyMovingAverage.unitBallProbability volume, u (shift F alpha 1 ξ x) = 0 := by
    filter_upwards [HardyMovingAverage.unitBallProbability_ae_norm (volume : Measure E)] with ξ hξ
    by_contra hne
    have hym : shift F alpha 1 ξ x ∈ tsupport u := subset_closure hne
    have hdist : dist x (shift F alpha 1 ξ x) ≤ alpha*infDist x F := by
      unfold shift
      rw [one_mul, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg alpha_pos.le infDist_nonneg)]
      exact mul_le_of_le_one_right (mul_nonneg alpha_pos.le infDist_nonneg) hξ
    exact (not_lt_of_ge hdist) (hnone _ hym)
  exact h (by unfold smoothed; rw [integral_congr_ae hz]; exact integral_zero _ _)

/-- Support of the averaged test lies in a fixed compact subset of Ω. -/
theorem smoothed_compact_subset (F : Set E) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E → ℝ) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ)
    (hu : u ≠ 0) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Fᶜ ∧ Function.support (smoothed F alpha u) ⊆ K := by
  have hsup : (tsupport u).Nonempty := by
    by_contra! h
    apply hu
    funext x
    by_contra hn
    have hx : x ∈ tsupport u := subset_closure hn
    rw [h] at hx
    exact hx
  obtain ⟨y,hy,hmin⟩ := hcomp.exists_isMinOn hsup (continuous_infDist_pt F).continuousOn
  obtain ⟨R,hR⟩ := hcomp.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (fun x : E => x) (tsupport u))
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn (continuous_infDist_pt F).continuousOn
  let m := infDist y F
  have hm : 0 < m := (hF.notMem_iff_infDist_pos hne).mp (hs hy)
  let K := closedBall (0:E) (R+alpha*(M/(1-alpha))) ∩ {x : E | m/(1+alpha) ≤ infDist x F}
  have hclosed : IsClosed {x : E | m/(1+alpha) ≤ infDist x F} := isClosed_le continuous_const (continuous_infDist_pt F)
  refine ⟨K,(isCompact_closedBall _ _).inter_right hclosed,?_,?_⟩
  · intro x hx
    exact (hF.notMem_iff_infDist_pos hne).mpr (lt_of_lt_of_le (div_pos hm (add_pos_of_pos_of_nonneg zero_lt_one alpha_pos.le)) hx.2)
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := smoothed_witness F u x hx
    have hzmin : m ≤ infDist z F := hmin hz
    have hzd : infDist z F ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)
    have hdlip := (Metric.lipschitz_infDist_pt F).dist_le_mul x z
    rw [NNReal.coe_one,one_mul, Real.dist_eq] at hdlip
    have hab := abs_le.mp hdlip
    have hlo : m/(1+alpha) ≤ infDist x F := by
      apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one alpha_pos.le)).2
      linarith
    have hhi : infDist x F ≤ M/(1-alpha) := by
      apply (le_div_iff₀ (sub_pos.mpr alpha_lt_one)).2
      linarith
    have hnorm : ‖x‖ ≤ ‖z‖+dist x z := by
      have hh := norm_add_le z (x-z)
      rw [show z+(x-z)=x by abel, ← dist_eq_norm] at hh
      exact hh
    refine ⟨?_,hlo⟩
    rw [mem_closedBall,dist_zero_right]
    exact hnorm.trans (add_le_add (hR z hz) (hxz.trans (mul_le_mul_of_nonneg_left hhi alpha_pos.le)))

/-- Local finiteness of anchors and compact test support imply finite weighted
sequence norm. The geometric local-finiteness premise is independent of u. -/
theorem sampled_norm_finite (F : Set E) (hF : IsClosed F) (hne : F.Nonempty)
    (u : E → ℝ) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ Fᶜ) (hu : u ≠ 0)
    (anchor : ℕ → E) (s : ℕ → ℝ) (p : ℝ) (hp : 0 < p)
    (hLocal : ∀ K : Set E, IsCompact K → K ⊆ Fᶜ → {i | anchor i ∈ K}.Finite) :
    weightedNorm (fun i => ENNReal.ofReal (s i)) (fun i => smoothed F alpha u (anchor i)) p ≠ ⊤ := by
  obtain ⟨K,hK,hKO,hsub⟩ := smoothed_compact_subset F hF hne u hcomp hs hu
  let T := (hLocal K hK hKO).toFinset
  unfold weightedNorm
  apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
  have heq : (∑' i, ENNReal.ofReal (s i)*(ENNReal.ofReal |smoothed F alpha u (anchor i)|)^p) =
      ∑ i ∈ T, ENNReal.ofReal (s i)*(ENNReal.ofReal |smoothed F alpha u (anchor i)|)^p := by
    apply tsum_eq_sum
    intro i hi
    have hzero : smoothed F alpha u (anchor i) = 0 := by
      by_contra hn
      exact hi (by simpa [T] using hsub hn)
    rw [hzero,abs_zero,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos hp,mul_zero]
  rw [heq]
  exact ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))

#print axioms c1_compact_lipschitz
#print axioms smoothed_witness
#print axioms smoothed_compact_subset
#print axioms sampled_norm_finite
end
end HardyEffectiveSourceTests

end AvkhadievHardyProblem8
