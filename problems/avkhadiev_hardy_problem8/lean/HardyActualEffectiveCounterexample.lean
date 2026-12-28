module
public import problems.avkhadiev_hardy_problem8.lean.HardyActualTransport
public import problems.avkhadiev_hardy_problem8.lean.HardyActualQHOverlap
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectiveSourceConclusion
public import problems.avkhadiev_hardy_problem8.lean.HardyEffectivePathDataSupport
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open Set Metric MeasureTheory Filter Function Topology
open scoped ENNReal NNReal ContDiff Topology BigOperators
namespace HardyActualEffectiveCounterexample
noncomputable section
open Classical HardyGlobalPathLift HardyActualAnchorIndex HardyActualTransport HardyActualQHBalls
open HardyEffectiveSourceWeights HardyEffectiveSourceTests HardyEffectiveSourceConclusion
open HardyEffectivePathData HardyEffectiveFinal HardyEffectiveTransportConstants HardyWeightedOperator
open HardyBranchingCertificate HardyBranchingBounds
open HardyGlobalPathComplete
abbrev E := HardyEffectiveSourceWeights.E3
abbrev J := HardyAnchorGeometry.J
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

local instance : Finite J := HardyAnchorGeometry.sites_finite
local instance : Fintype J := HardyBranchingCertificate.instFintypeSite

/-- Literal anchor ball multiplicity, transferred from periods and words
to the bijective enumeration used by the countable norm theorem. -/
theorem actual_overlap (x : E) (R : ℝ) (hR : 180≤R) :
    (∑' i : ℕ, (openPolyBall (anchorN i) R).indicator (fun _ => (1:ℝ≥0∞)) x) ≤ ENNReal.ofReal (Real.exp (20*R)) := by
  let f := fun i : AIndex => (openPolyBall (anchor i.1 i.2) R).indicator (fun _ => (1:ℝ≥0∞)) x
  change (∑' i : ℕ, f (enum i)) ≤ _
  rw [enum.tsum_eq]
  exact HardyActualQHOverlap.openPolyBall_overlap x R hR

theorem actual_gibbs_normalized :
    ∑ j : J, gibbsWeight ((2:ℝ)^(-256:ℤ)) actualZ (siteCost j) = 1 := by
  have hZ : 0 < actualZ := by linarith [literal_branching_gain, show 0 < (2:ℝ)^(-13:ℤ) by positivity]
  unfold gibbsWeight
  rw [← Finset.sum_div]
  change actualZ/actualZ=1
  exact div_self hZ.ne'

/-- Actual per-test estimate on the literal periodic IFS complement.
There are no geometric or analytic certificate premises. -/
theorem actual_per_test (p : ℝ) (hp : (2:ℝ)^640 ≤ p) (u : E → ℝ)
    (hu : ContDiff ℝ 1 u) (hcomp : HasCompactSupport u) (hs : tsupport u ⊆ globalFᶜ) (hu0 : u ≠ 0) :
    eLpNorm u (ENNReal.ofReal p) (HardySmoothingNorm.weightedMeasure globalF) ≤
      ENNReal.ofReal (p*(1-(2:ℝ)^(-24:ℤ))) *
        eLpNorm (kernel globalF u) (ENNReal.ofReal p) (HardySmoothingNorm.weightedMeasure globalF) := by
  let μ := HardySmoothingNorm.weightedMeasure globalF
  let v := HardySmoothingError.smoothed globalF alpha u
  let V := fun i => v (anchorN i)
  let f := power globalF u p
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hp1 : 1 ≤ p := (show (1:ℝ) ≤ 2^640 from one_le_pow₀ (by norm_num)).trans hp
  have hv : Measurable v := HardySmoothingError.smoothed_measurable globalF alpha u hu.continuous
  have hV : weightedNorm (fun i => ENNReal.ofReal (scale i)) V p ≠ ⊤ :=
    sampled_norm_finite globalF globalF_closed globalF_ne u hcomp hs hu0 anchorN scale p hp0 anchor_locallyFinite
  have hG : (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) ≠ ⊤ := by
    change (∫⁻ x, ENNReal.ofReal (power globalF u p x) ∂μ)^(1/p) ≠ ⊤
    rw [lintegral_energy_eq globalF globalF_closed globalF_ne u hu hcomp hs p hp0]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hG_eq : eLpNorm (kernel globalF u) (ENNReal.ofReal p) μ =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
    rw [source_energy_norm globalF globalF_closed globalF_ne u hu hcomp hs p hp0]
    change _ = (∫⁻ x, ENNReal.ofReal (power globalF u p x) ∂μ)^(1/p)
    rw [lintegral_energy_eq globalF globalF_closed globalF_ne u hu hcomp hs p hp0]
  have hSmooth : eLpNorm (u-v) (ENNReal.ofReal p) μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ)^(1/p) := by
    rw [← hG_eq]
    exact HardySmoothingNorm.smoothing_eLpNorm globalF globalF_closed globalF_ne u hu p hp1
  have hfint := weighted_energy_integrable globalF globalF_closed globalF_ne u hu hcomp hs p hp0
  rw [hG_eq]
  apply HardyEffectivePathDataSupport.per_test_from_path_data μ u v hv f (power_measurable globalF u hu p) (power_nonneg globalF u p)
    cover edgeBall coverBall (fun i => openPolyBall_measurable _ _) (fun i => openPolyBall_measurable _ _)
    (fun i => openPolyBall_measurable _ _) _ (Finset.univ : Finset J) child scale V siteCost actualZ p hp
    (Finset.univ_nonempty_iff.mpr literal_retained_nonempty) literal_branching_gain actualZ_log_upper scale_pos
    (fun i j _ => child_scale i j) (fun j _ => cost_bounds j) actual_gibbs_normalized hV hG
    (fun _ => hfint.integrableOn) (fun _ => hfint.integrableOn) _ _ _ _ _ hSmooth
  · rw [cover_eq]
    exact weighted_compl_restrict globalF globalF_closed
  · intro i
    exact (measure_mono (HardyGlobalAssembly.cell_subset cover i)).trans (cover_volume i)
  · intro x
    exact actual_overlap x 181 (by norm_num)
  · intro x
    exact actual_overlap x (D+3) (by linarith [D_large])
  · intro i j _
    exact actual_edge_transport u hu hcomp hs p hp1 i j
  · intro i x hx
    exact actual_cover_transport u hu hcomp hs p hp1 i x
      (HardyGlobalAssembly.cell_subset cover i hx)

/-- Actual open proper complement is path connected. The literal IFS
retained family is nonempty by the finite branching certificate, so the
earlier shrinking-obstacle geometry applies without assumptions. -/
theorem actual_domain_pathConnected : IsPathConnected globalFᶜ := by
  have h := HardyRetainedPrisms.literal_retained_domain literal_retained_nonempty
  have hp : IsPathConnected (HardyAnchorGeometry.Cᶜ) := h.2.2.2.2.2.1
  have hl := hp.image HardyAnchorNetLift.coordToEuclid.continuous
  have heq : HardyAnchorNetLift.coordToEuclid '' HardyAnchorGeometry.Cᶜ = globalFᶜ := by
    change HardyAnchorGeometry.lift (HardyAnchorGeometry.Cᶜ) = (HardyAnchorGeometry.lift HardyAnchorGeometry.C)ᶜ
    rw [HardyAnchorGeometry.lift_eq_preimage,HardyAnchorGeometry.lift_eq_preimage]
    rfl
  rwa [heq] at hl

/-- Literal source lower bound for the actual rational finite-IFS
counterexample, with no geometric realization premise. -/
theorem actual_source_constant_lower (p : ℝ) (hp : (2:ℝ)^640 ≤ p) :
    (1/(p*(1-(2:ℝ)^(-24:ℤ))))^p ≤ HardySourceCrosswalk.sourceConstant globalFᶜ p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hQ : 0 < p*(1-(2:ℝ)^(-24:ℤ)) := mul_pos hp0 (by norm_num)
  rw [HardySourceCrosswalk.sourceConstant_eq globalFᶜ globalF_closed.isOpen_compl (by
    intro h
    have hh := globalF_ne
    rw [← compl_compl globalF,h,compl_univ] at hh
    exact not_nonempty_empty hh) p, compl_compl]
  unfold HardyQuotient.hardyConstant
  apply le_csInf (HardyQuotient.quotients_nonempty volume 1 globalF globalF_closed actual_domain_pathConnected.nonempty p)
  rintro q ⟨u,hu,rfl⟩
  obtain ⟨huc,hcomp,hs,hu0⟩ := hu
  exact quotient_from_norm globalF globalF_closed globalF_ne u huc hcomp hs hu0 p _ hp0 hQ
    (actual_per_test p hp u huc hcomp hs hu0)

theorem actual_source_constant_strict (p : ℝ) (hp : (2:ℝ)^640 ≤ p) :
    (1/p)^p < HardySourceCrosswalk.sourceConstant globalFᶜ p := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hQ : 0 < p*(1-(2:ℝ)^(-24:ℤ)) := mul_pos hp0 (by norm_num)
  apply lt_of_lt_of_le _ (actual_source_constant_lower p hp)
  apply Real.rpow_lt_rpow (by positivity) _ hp0
  exact (div_lt_div_iff_of_pos_left zero_lt_one hp0 hQ).2
    (by nlinarith [mul_pos hp0 (show (0:ℝ)<2^(-24:ℤ) by positivity)])

/-- Unconditional existential negative answer in dimension three,
with the same connected nonempty proper open domain for every
real p≥2^640. The source constant uses distance to the frontier
and actual Euclidean gradient of compact C¹ tests. -/
theorem effective_counterexample :
    ∃ Ω : Set E, IsOpen Ω ∧ Ω.Nonempty ∧ Ω ≠ univ ∧ IsPathConnected Ω ∧
      ∀ p : ℝ, (2:ℝ)^640 ≤ p →
        (1/(p*(1-(2:ℝ)^(-24:ℤ))))^p ≤ HardySourceCrosswalk.sourceConstant Ω p ∧
        (1/p)^p < HardySourceCrosswalk.sourceConstant Ω p := by
  refine ⟨globalFᶜ,globalF_closed.isOpen_compl,actual_domain_pathConnected.nonempty,?_,
    actual_domain_pathConnected,fun p hp => ⟨actual_source_constant_lower p hp,actual_source_constant_strict p hp⟩⟩
  intro h
  have hh := globalF_ne
  rw [← compl_compl globalF,h,compl_univ] at hh
  exact not_nonempty_empty hh

#print axioms actual_overlap
#print axioms actual_gibbs_normalized
#print axioms actual_per_test
#print axioms actual_domain_pathConnected
#print axioms actual_source_constant_lower
#print axioms actual_source_constant_strict
#print axioms effective_counterexample
end
end HardyActualEffectiveCounterexample

end AvkhadievHardyProblem8
