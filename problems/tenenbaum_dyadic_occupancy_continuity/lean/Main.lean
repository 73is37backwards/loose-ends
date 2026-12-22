module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.CDFEndpoint
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ModelLaw
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrefixStrict
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FairAtom
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ActivationDivergence
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeEnumeration
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.OpenBins

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

/-- Literal open-left dyadic convention in Tenenbaum's notation. -/
theorem mem_lowerBins_literal (n:ℕ) (k:ℤ) :
    k∈lowerBins n ↔ ∃ d∈n.divisors,(2:ℝ)^(k:ℝ)<(d:ℝ) ∧ (d:ℝ)≤(2:ℝ)^((k:ℝ)+1) := by
  constructor
  · intro hk
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hk
    have hdpos : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hceil : ⌈Real.logb 2 (d:ℝ)⌉=k+1 := by omega
    obtain ⟨hl,hu⟩ := Int.ceil_eq_iff.mp hceil
    push_cast at hl hu
    refine ⟨d,hd,?_,?_⟩
    · exact (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2) hdpos).mp (by linarith)
    · exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hdpos).mp hu
  · rintro ⟨d,hd,hl,hr⟩
    have hdpos : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hl' := (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2) hdpos).mpr hl
    have hr' := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hdpos).mpr hr
    refine Finset.mem_image.mpr ⟨d,hd,?_⟩
    have hceil : ⌈Real.logb 2 (d:ℝ)⌉=k+1 := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      constructor <;> linarith
    omega

/-- The probability law of the limiting normalized occupancy in the
independent geometric prime-exponent model. -/
def occupancyLaw (e:ℕ≃Nat.Primes) : Measure ℝ :=
  (fullModel e).map (limitOccupancy e)

instance occupancyLaw_probability (e:ℕ≃Nat.Primes) : IsProbabilityMeasure (occupancyLaw e) :=
  (Measure.isProbabilityMeasure_map_iff (limitOccupancy_measurable e).aemeasurable).2 inferInstance

theorem lower_bounded_lip_law (e:ℕ≃Nat.Primes) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage) :
    BoundedLipLaw lowerDyadicRatio (occupancyLaw e) := by
  intro f L B hL hB hLip hbound
  have hf : Continuous f := (show LipschitzWith ⟨L,hL⟩ f from
    lipschitzWith_iff_dist_le_mul.mpr (fun x y=>by rw [Real.dist_eq,Real.dist_eq];exact hLip x y)).continuous
  rw [occupancyLaw,integral_map (limitOccupancy_measurable e).aemeasurable hf.measurable.aestronglyMeasurable]
  exact lower_dyadic_model_law e splitAverage hC hM f L B hL hB.le hLip hbound

theorem upper_bounded_lip_law (e:ℕ≃Nat.Primes) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage) :
    BoundedLipLaw upperDyadicRatio (occupancyLaw e) := by
  intro f L B hL hB hLip hbound
  have H := (dyadic_lipschitz_average_diff f L hL hLip).add
    (lower_bounded_lip_law e splitAverage hC hM f L B hL hB hLip hbound)
  simpa only [sub_add_cancel,zero_add] using H

theorem occupancyLaw_positive_atom_zero (e:ℕ≃Nat.Primes)
    (hQ:MertensRecipQuant) (z:ℝ) (hz:0<z) :
    occupancyLaw e {z}=0 := by
  rw [occupancyLaw,Measure.map_apply (limitOccupancy_measurable e) (measurableSet_singleton z)]
  exact positive_atom_zero (fun i=>(e i).val) (fun i=>(e i).property.two_le)
    (prime_activation_divergence e) (limitOccupancy e) (limitOccupancy_measurable e) z hz
    (finiteStrict_ae hQ e)

theorem occupancyLaw_no_atoms (e:ℕ≃Nat.Primes) (hQ:MertensRecipQuant)
    (splitAverage:ℕ→ℕ→ℝ) (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∀ z,occupancyLaw e {z}=0 := by
  intro z
  by_cases hz:0<z
  · exact occupancyLaw_positive_atom_zero e hQ z hz
  · have h0 := cdf_zero_of_small_ratio upperDyadicRatio (occupancyLaw e)
        (upper_bounded_lip_law e splitAverage hC hM) hSmall
    have hmass := (ofReal_cdf (occupancyLaw e) 0).symm
    rw [h0,ENNReal.ofReal_zero] at hmass
    apply le_antisymm _ bot_le
    exact (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr (le_of_not_gt hz)))).trans_eq hmass

/-- Tenenbaum's distribution question: the limiting CDF of τ⁺(n)/τ(n)
is continuous at every real number, and the natural density exists for
every threshold. The explicit hypotheses are the already established
quantitative reciprocal Mertens estimate, Uyar's two fixed approximation
lemmas, and Hall–Tenenbaum's small-ratio upper bound. -/
theorem tenenbaum_occupancy_continuity_for_model (e:ℕ≃Nat.Primes)
    (hQ:MertensRecipQuant) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    Continuous (cdf (occupancyLaw e) : ℝ→ℝ) ∧
      ∀ z,Tendsto (distributionCount lowerDyadicRatio z) atTop (𝓝 (cdf (occupancyLaw e) z)) := by
  have hc := cdf_continuous_of_no_atoms (occupancyLaw e) (occupancyLaw_no_atoms e hQ splitAverage hC hM hSmall)
  exact ⟨hc,fun z=>cdf_count_limit lowerDyadicRatio (occupancyLaw e)
    (lower_bounded_lip_law e splitAverage hC hM) z hc.continuousAt⟩

theorem open_bounded_lip_law (e:ℕ≃Nat.Primes) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage) :
    BoundedLipLaw openDyadicRatio (occupancyLaw e) := by
  intro f L B hL hB hLip hbound
  exact open_law_from_upper f L hL hLip _ (upper_bounded_lip_law e splitAverage hC hM f L B hL hB hLip hbound)

/-- Literal existential limiting distribution (with no chosen prime
enumeration in the statement). -/
theorem tenenbaum_occupancy_continuity
    (hQ:MertensRecipQuant) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ z, Tendsto (distributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (distributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (distributionCount openDyadicRatio z) atTop (𝓝 (ν z)) := by
  let e : ℕ≃Nat.Primes := primeEnumeration
  have H := tenenbaum_occupancy_continuity_for_model e hQ splitAverage hC hM hSmall
  exact ⟨cdf (occupancyLaw e),H.1,monotone_cdf _,tendsto_cdf_atBot _,tendsto_cdf_atTop _,fun z=>⟨H.2 z,
    cdf_count_limit upperDyadicRatio (occupancyLaw e) (upper_bounded_lip_law e splitAverage hC hM) z H.1.continuousAt,
    cdf_count_limit openDyadicRatio (occupancyLaw e) (open_bounded_lip_law e splitAverage hC hM) z H.1.continuousAt⟩⟩

def realDistributionSet (a:ℕ→ℝ) (z x:ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n=>a n≤z)

def realDistributionCount (a:ℕ→ℝ) (z x:ℝ) : ℝ :=
  ((realDistributionSet a z x).card:ℝ)/x

theorem mem_realDistributionSet {a:ℕ→ℝ} {z x:ℝ} {n:ℕ} :
    n∈realDistributionSet a z x ↔ 0<n ∧ (n:ℝ)≤x ∧ a n≤z := by
  unfold realDistributionSet
  simp only [Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hpos,hfloor⟩,hA⟩
    exact ⟨by omega,(Nat.le_floor_iff' (by omega : n≠0)).mp hfloor,hA⟩
  · rintro ⟨hpos,hx,hA⟩
    exact ⟨⟨by omega,(Nat.le_floor_iff' (ne_of_gt hpos)).mpr hx⟩,hA⟩

theorem realDistributionCount_limit {a:ℕ→ℝ} {z d:ℝ}
    (h:Tendsto (distributionCount a z) atTop (𝓝 d)) :
    Tendsto (realDistributionCount a z) atTop (𝓝 d) := by
  have hi := h.comp (tendsto_nat_floor_atTop : Tendsto (fun x:ℝ=>⌊x⌋₊) atTop atTop)
  have hr : Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)/x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have H := hi.mul hr
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hpos : (0:ℝ)<x := by linarith
  have hf : 0<⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0≤x)).mpr (by simpa using hx)
  have hfr : (0:ℝ)<⌊x⌋₊ := by exact_mod_cast hf
  unfold distributionCount realDistributionCount realDistributionSet
  change (((Finset.Icc 1 ⌊x⌋₊).filter (fun n=>a n≤z)).card:ℝ)/(⌊x⌋₊:ℝ)*((⌊x⌋₊:ℝ)/x) = _
  field_simp

theorem tenenbaum_occupancy_continuity_real
    (hQ:MertensRecipQuant) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ z, Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z)) := by
  obtain ⟨ν,hc,hm,hbot,htop,hlim⟩:=tenenbaum_occupancy_continuity hQ splitAverage hC hM hSmall
  exact ⟨ν,hc,hm,hbot,htop,fun z=>⟨realDistributionCount_limit (hlim z).1,
    realDistributionCount_limit (hlim z).2.1,realDistributionCount_limit (hlim z).2.2⟩⟩

#print axioms tenenbaum_occupancy_continuity_real
#print axioms tenenbaum_occupancy_continuity
#print axioms mem_lowerBins_literal

end
end Occupancy

