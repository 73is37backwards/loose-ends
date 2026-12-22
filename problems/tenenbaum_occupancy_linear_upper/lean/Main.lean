module

public import problems.tenenbaum_occupancy_linear_upper.lean.PowerfulLimit
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperSquarefree
public import problems.tenenbaum_occupancy_linear_lower.lean.Main
public import problems.tenenbaum_occupancy_full_support.lean.Main

@[expose] public section
open Occupancy MeasureTheory ProbabilityTheory Filter Set Finset ErdosHall
open scoped ENNReal Topology
namespace Occupancy
noncomputable section

/-- Linear upper bound for the full geometric-prime model, using only
the quantitative reciprocal-prime theorem as analytic input. -/
theorem occupancyLaw_linear_upper (e:ℕ≃Nat.Primes) (hQ:MertensRecipQuant) :
    ∃ C:ℝ,0<C ∧ ∀ z:ℝ,0<z → cdf (occupancyLaw e) z≤C*z := by
  obtain ⟨C,hC,hs⟩:=squarefree_grid_linear_upper hQ
  refine ⟨C*powerTauConstant,mul_pos hC powerTauConstant_pos,?_⟩
  intro z hz
  have H := full_model_linear_upper e C z hC.le hz hs
  rw [cdf_eq_real,occupancyLaw,measureReal_def,Measure.map_apply
    (limitOccupancy_measurable e) measurableSet_Iic,←measureReal_def]
  exact H

/-- Matching linear bounds, continuous strictly increasing CDF and literal real-cutoff
density limits for all three endpoint conventions. The previously established
quantitative Mertens, Uyar approximation, and Hall–Tenenbaum bound enter
as explicit hypotheses; no upper-tail assumption is used. -/
theorem tenenbaum_occupancy_linear_order
    (hQ:MertensRecipQuant) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧ StrictMonoOn ν (Icc 0 1) ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      (∀ z,Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z))) ∧
      ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ z:ℝ,0<z→z<1→c*z≤ν z ∧ ν z≤C*z := by
  let e:=primeEnumeration
  have h := tenenbaum_occupancy_continuity_for_model e hQ splitAverage hC hM hSmall
  refine ⟨cdf (occupancyLaw e),h.1,monotone_cdf _,
    OccupancySupport.occupancyLaw_cdf_strictMono e hQ splitAverage hC hM hSmall,
    tendsto_cdf_atBot _,tendsto_cdf_atTop _,?_,?_⟩
  · intro z
    exact ⟨realDistributionCount_limit (h.2 z),
      realDistributionCount_limit (cdf_count_limit upperDyadicRatio (occupancyLaw e)
        (upper_bounded_lip_law e splitAverage hC hM) z h.1.continuousAt),
      realDistributionCount_limit (cdf_count_limit openDyadicRatio (occupancyLaw e)
        (open_bounded_lip_law e splitAverage hC hM) z h.1.continuousAt)⟩
  · obtain ⟨c,hc,hl⟩:=occupancyLaw_linear_lower e hQ
    obtain ⟨C,hC,hu⟩:=occupancyLaw_linear_upper e hQ
    exact ⟨c,C,hc,hC,fun z hz hz1=>⟨hl z hz hz1,hu z hz⟩⟩

#print axioms occupancyLaw_linear_upper
#print axioms tenenbaum_occupancy_linear_order
end
end Occupancy
