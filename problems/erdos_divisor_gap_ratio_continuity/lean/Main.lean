module

public import problems.erdos_divisor_gap_ratio_continuity.lean.Arithmetic
public import problems.erdos_divisor_gap_ratio_continuity.lean.Identity
public import problems.erdos_divisor_gap_ratio_continuity.lean.EnvelopeLower
public import problems.erdos_divisor_gap_ratio_continuity.lean.Crosswalk
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Main

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace GapRatio
noncomputable section
open Occupancy

theorem mean_ratio_continuity_for_model (r:ℝ) (hr:0<r)
    (hStop:StoppedApprox (meanDivisorRatio r))
    (hSmall:SmallRatioBound upperDyadicRatio) (e:ℕ≃Nat.Primes) :
    Continuous (cdf (reflectLaw (statLaw (ratioDeficit r) e)):ℝ→ℝ) ∧
      ∀ z,Tendsto (distributionCount (meanDivisorRatio r) z) atTop
        (𝓝 (cdf (reflectLaw (statLaw (ratioDeficit r) e)) z)) := by
  let Q:=ratioDeficit r
  let c : ℕ→ℝ := fun p=>Real.exp (-r*Real.log p)/2
  let a := r*Real.log 2*Real.exp (-(r*Real.log 2))/2
  have ha : 0<a := by
    dsimp [a]
    exact div_pos (mul_pos (ratioRate_pos r hr) (Real.exp_pos _)) (by norm_num)
  have hcompare : ∀ n:ℕ,0<n → a*upperDyadicRatio n≤Q n := by
    intro n _
    have H := mul_le_mul_of_nonneg_left (upperDyadic_le_occupancy n) ha.le
    have H' := dyadic_envelope_lower r hr n
    change _ ≤ Q n at H'
    exact H.trans (calc
      a*(2*occupancy n)=r*Real.log 2*Real.exp (-(r*Real.log 2))*occupancy n := by dsimp [a];ring
      _ ≤ Q n := H')
  have hs := stoppedApprox_complement Q (meanDivisorRatio r) hStop (ratioDeficit_eq_one_sub_mean r hr)
  have hc : ∀ p:ℕ,p.Prime→0<c p := by intro p _; dsimp [c]; positivity
  have hcon : UniformPrimeContract Q c := ratioDeficit_insert_contract r hr
  obtain ⟨hcdf,hlim⟩:=reflected_continuous_distribution Q (ratioDeficit_nonneg r hr) (ratioDeficit_dvd_anti r hr) hs c hc hcon a ha hcompare hSmall e
  refine ⟨hcdf,fun z=>?_⟩
  apply (hlim z).congr'
  exact Eventually.of_forall (fun N=>distributionCount_pos_congr _ _ (fun n hn=>by dsimp [Q]; rw [ratioDeficit_eq_one_sub_mean r hr n hn]; ring) z N)

/-- Continuous limiting distribution of the powered consecutive-divisor
ratio mean, with the published stopped-smooth approximation and published
small-dyadic-ratio bound stated explicitly. -/
theorem erdos_powered_divisor_ratio_continuity (r:ℝ) (hr:0<r)
    (hStop:StoppedApprox (meanDivisorRatio r))
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ z, Tendsto (realDistributionCount (meanDivisorRatio r) z) atTop (𝓝 (ν z)) := by
  let e : ℕ≃Nat.Primes := primeEnumeration
  let μ := reflectLaw (statLaw (ratioDeficit r) e)
  have H := mean_ratio_continuity_for_model r hr hStop hSmall e
  exact ⟨cdf μ,H.1,monotone_cdf μ,tendsto_cdf_atBot μ,tendsto_cdf_atTop μ,
    fun z=>realDistributionCount_limit (H.2 z)⟩

end
end GapRatio

#print axioms GapRatio.mean_ratio_continuity_for_model
#print axioms GapRatio.erdos_powered_divisor_ratio_continuity

