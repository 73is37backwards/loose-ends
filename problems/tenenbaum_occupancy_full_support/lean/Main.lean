module

public import problems.tenenbaum_occupancy_full_support.lean.SupportEndpoint
public import problems.tenenbaum_occupancy_full_support.lean.CoreDense
public import problems.tenenbaum_occupancy_full_support.lean.Cylinder
public import problems.tenenbaum_occupancy_full_support.lean.LowerLimit
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Main

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Occupancy
open scoped ENNReal Topology
namespace OccupancySupport
noncomputable section

/-- Positivity of the model limit already follows from the small-ratio
Hall–Tenenbaum bound and the identification of the limiting law. -/
theorem model_positive_ae (e:ℕ≃Nat.Primes) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∀ᵐ v ∂fullModel e,0<limitOccupancy e v := by
  have h0 := cdf_zero_of_small_ratio upperDyadicRatio (occupancyLaw e)
    (upper_bounded_lip_law e splitAverage hC hM) hSmall
  have hm := (ofReal_cdf (occupancyLaw e) 0).symm
  rw [h0,ENNReal.ofReal_zero,occupancyLaw,Measure.map_apply
    (limitOccupancy_measurable e) measurableSet_Iic] at hm
  apply ae_iff.mpr
  simpa only [not_lt,Set.preimage,Set.mem_Iic] using hm

/-- Every finite-core occupancy value belongs to the support of the limiting
law. Arbitrarily late rough tails can be chosen almost completely separated
at twice the width of the finite core. -/
theorem finiteCore_neighborhood_positive (e:ℕ≃Nat.Primes)
    (hZ:∀ᵐ v ∂fullModel e,0<limitOccupancy e v) (m:ℕ) (hm:0<m) (ε:ℝ) (hε:0<ε) :
    0<occupancyLaw e (Ioo (occupancy m-ε) (occupancy m+ε)) := by
  let s:=2*coreWidth m
  have hs : 0<s := by dsimp [s];have := coreWidth_pos m hm; positivity
  obtain ⟨H,hH,hgood⟩:=wideTail_good_positive s hs e (ε/4) (by positivity) m hZ
  let A : Set (ℕ→ℕ):={v | 1-ε/4<wideTailLimit s e H v}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (wideTailLimit_measurable s e H)
  have hdep : ∀ v w:ℕ→ℕ,(∀ i,H<(e i).val→v i=w i)→(v∈A ↔ w∈A) := by
    intro v w h
    change 1-ε/4<wideTailLimit s e H v ↔ 1-ε/4<wideTailLimit s e H w
    rw [wideTailLimit_ignores_prefix s e H v w h]
  have hcell:=prefix_tail_positive e H m A hA hdep hgood.ne'
  rw [occupancyLaw,Measure.map_apply (limitOccupancy_measurable e) measurableSet_Ioo]
  apply lt_of_lt_of_le (pos_iff_ne_zero.mpr hcell)
  apply measure_mono
  intro v hv
  obtain ⟨hprefix,htail⟩:=hv
  have hcore:=prefixCell_realizes e H m hm hH v hprefix
  obtain ⟨hlo,hhi⟩:=occupancy_limit_bounds e H m v hm hcore
  have hf0 := occupancy_nonneg m
  have hf1 := occupancy_le_one m
  change 1-ε/4<wideTailLimit s e H v at htail
  have H1 : occupancy m*(1-ε/2) ≤ occupancy m*(2*wideTailLimit s e H v-1) :=
    mul_le_mul_of_nonneg_left (by linarith) hf0
  have H2 : occupancy m-ε/2≤occupancy m*(1-ε/2) := by
    nlinarith [mul_le_mul_of_nonneg_right hf1 (show 0≤ε/2 by positivity)]
  have H3 : occupancy m-ε/2≤limitOccupancy e v := (H2.trans H1).trans hlo
  exact ⟨by linarith,by linarith⟩

/-- Every nonempty open subinterval of [0,1] has positive probability. -/
theorem occupancyLaw_full_support (e:ℕ≃Nat.Primes) (hQ:MertensRecipQuant)
    (splitAverage:ℕ→ℕ→ℝ) (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∀ a b:ℝ,0≤a → b≤1 → a<b → 0<occupancyLaw e (Ioo a b) := by
  apply fullSupport_of_dense_values (occupancyLaw e)
  · exact finiteCore_neighborhood_positive e (model_positive_ae e splitAverage hC hM hSmall)
  · intro x hx ε hε
    obtain ⟨p,q,k,hp,hq,_,_,_,h⟩:=finite_core_dense hQ x ε hx.1 hx.2 hε 0
    exact ⟨p^k*q^k,mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),h⟩

theorem occupancyLaw_cdf_strictMono (e:ℕ≃Nat.Primes) (hQ:MertensRecipQuant)
    (splitAverage:ℕ→ℕ→ℝ) (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    StrictMonoOn (cdf (occupancyLaw e) : ℝ→ℝ) (Icc 0 1) :=
  cdf_strictMono_of_fullSupport _ (occupancyLaw_full_support e hQ splitAverage hC hM hSmall)

/-- Literal strengthening of the distribution theorem: the common continuous
limiting distribution for all three endpoint conventions is strictly increasing
on the entire closed unit interval. -/
theorem tenenbaum_occupancy_strict_increasing
    (hQ:MertensRecipQuant) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∃ ν : ℝ→ℝ, Continuous ν ∧ Monotone ν ∧ StrictMonoOn ν (Icc 0 1) ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      ∀ z, Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z)) := by
  let e:=primeEnumeration
  have h := tenenbaum_occupancy_continuity_for_model e hQ splitAverage hC hM hSmall
  refine ⟨cdf (occupancyLaw e),h.1,monotone_cdf _,
    occupancyLaw_cdf_strictMono e hQ splitAverage hC hM hSmall,tendsto_cdf_atBot _,tendsto_cdf_atTop _,?_⟩
  intro z
  exact ⟨realDistributionCount_limit (h.2 z),
    realDistributionCount_limit (cdf_count_limit upperDyadicRatio (occupancyLaw e)
      (upper_bounded_lip_law e splitAverage hC hM) z h.1.continuousAt),
    realDistributionCount_limit (cdf_count_limit openDyadicRatio (occupancyLaw e)
      (open_bounded_lip_law e splitAverage hC hM) z h.1.continuousAt)⟩

#print axioms occupancyLaw_full_support
#print axioms occupancyLaw_cdf_strictMono
#print axioms tenenbaum_occupancy_strict_increasing
end
end OccupancySupport
