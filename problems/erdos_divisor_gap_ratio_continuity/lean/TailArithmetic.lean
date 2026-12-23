module

public import problems.erdos_divisor_gap_ratio_continuity.lean.TailTransfer

@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace GapRatio
noncomputable section
open Occupancy

def ratioUpperTailSet (r z X:ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun n=>1-z≤meanDivisorRatio r n)

def ratioUpperTailCount (r z X:ℝ) : ℝ :=
  ((ratioUpperTailSet r z X).card:ℝ)/X

theorem ratioUpperTailCount_eq (r:ℝ) (hr:0<r) (z X:ℝ) :
    ratioUpperTailCount r z X = realDistributionCount (ratioDeficit r) z X := by
  unfold ratioUpperTailCount realDistributionCount ratioUpperTailSet realDistributionSet
  have Hset : (Finset.Icc 1 ⌊X⌋₊).filter (fun n=>1-z≤meanDivisorRatio r n) =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun n=>ratioDeficit r n≤z) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    apply and_congr_right
    intro hn
    rw [ratioDeficit_eq_one_sub_mean r hr n (by omega)]
    constructor <;> intro H <;> linarith
  rw [Hset]

theorem ratioDeficitLaw_continuous (r:ℝ) (hr:0<r) (hStop:StoppedApprox (meanDivisorRatio r))
    (hSmall:SmallRatioBound upperDyadicRatio) (e:ℕ≃Nat.Primes) :
    Continuous (cdf (statLaw (ratioDeficit r) e) : ℝ→ℝ) := by
  let Q:=ratioDeficit r
  let c:ℕ→ℝ:=fun p=>Real.exp (-r*Real.log p)/2
  let a:=ratioLowerConst r/2
  have ha:0<a := div_pos (ratioLowerConst_pos r hr) (by norm_num)
  have hc : ∀ p:ℕ,p.Prime→0<c p := by intro p _;dsimp [c];positivity
  have hs:=stoppedApprox_complement Q (meanDivisorRatio r) hStop (ratioDeficit_eq_one_sub_mean r hr)
  have hcompare : ∀ n:ℕ,0<n → a*upperDyadicRatio n≤Q n := by
    intro n _
    have H:=mul_le_mul_of_nonneg_left (upperDyadic_le_occupancy n) ha.le
    have H' := dyadic_envelope_lower r hr n
    change ratioLowerConst r * occupancy n≤Q n at H'
    exact H.trans (calc a*(2*occupancy n)=ratioLowerConst r*occupancy n:=by dsimp[a];ring
                         _≤Q n:=H')
  have ha' := statLaw_no_atoms Q (ratioDeficit_nonneg r hr) (ratioDeficit_dvd_anti r hr) hs c hc
        (ratioDeficit_insert_contract r hr) a ha hcompare hSmall e
  exact cdf_continuous_of_no_atoms _ ha'

/-- The probability of a normalized powered consecutive-divisor mean lying
within z of one is of exact linear order as z tends to zero. -/
theorem powered_ratio_upperTail_linear_of_occupancy (r:ℝ) (hr:0<r)
    (hStop:StoppedApprox (meanDivisorRatio r)) (hSmall:SmallRatioBound upperDyadicRatio)
    (h:∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ z:ℝ,0<z→z<1→c*z≤cdf (occupancyLaw primeEnumeration) z ∧ cdf (occupancyLaw primeEnumeration) z≤C*z) :
    ∃ T:ℝ→ℝ, Continuous T ∧ (∀z,Tendsto (ratioUpperTailCount r z) atTop (𝓝 (T z))) ∧
      ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀z:ℝ,0<z→z<1→c*z≤T z ∧ T z≤C*z := by
  let e:=primeEnumeration
  have hcont:=ratioDeficitLaw_continuous r hr hStop hSmall e
  refine ⟨cdf (statLaw (ratioDeficit r) e),hcont,?_,ratioDeficitLaw_linear_order r hr e h⟩
  intro z
  have hs:=stoppedApprox_complement (ratioDeficit r) (meanDivisorRatio r) hStop (ratioDeficit_eq_one_sub_mean r hr)
  have hLaw:=stat_bounded_lip_law (ratioDeficit r) (ratioDeficit_nonneg r hr) (ratioDeficit_dvd_anti r hr) hs e
  apply (realDistributionCount_limit (cdf_count_limit _ _ hLaw z hcont.continuousAt)).congr'
  exact Eventually.of_forall (fun X=>(ratioUpperTailCount_eq r hr z X).symm)

end
end GapRatio

#print axioms GapRatio.powered_ratio_upperTail_linear_of_occupancy

