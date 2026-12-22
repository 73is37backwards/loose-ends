module
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerStopMasks
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMaskBridge
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerQ
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall
open scoped BigOperators Topology Classical
namespace Occupancy
noncomputable section

def crossMassConstant (L:ℝ) : ℝ := 1+L/(1-Real.exp (-(1:ℝ)/2))

theorem crossMassConstant_nonneg {L:ℝ} (hL:0≤L) : 0≤crossMassConstant L := by
  unfold crossMassConstant
  have H := Real.exp_lt_one_iff.mpr (by norm_num:-(1:ℝ)/2<0)
  positivity

theorem crossingMask_controls {P:Finset ℕ} {B L:ℝ} (hB:Real.log 2<B) (hL:0≤L)
    {j:ℕ} {A:Finset P} (h:A∈crossingMasks P B L j) :
    B≤Real.log 2*(A.card:ℝ)-(j:ℝ) ∧
    Real.log 2*(A.card:ℝ)-(j:ℝ)≤B+Real.log 2*L ∧
    (∑i∈A,Real.log i.val)≤crossMassConstant L*Real.exp (j:ℝ) := by
  obtain ⟨ω,hω,rfl⟩:=mem_image.mp h
  obtain ⟨hcross,hgood⟩:=mem_crossingGoodAt.mp hω
  have hj:0<j:=by
    by_contra! h
    have he:j=0:=by omega
    subst j
    exact (not_le_of_gt hB) (hcross.1.trans (tiltY_zero ω))
  have H:=good_cross_controls tiltX tiltY tiltS B (Real.log 2) L 1 hL
    (Real.log_nonneg (by norm_num)) (by norm_num) ω j hj hcross hgood
    (tiltY_step ω j hj) (tiltS_bound ω j)
  have he:tiltN ω j=(prefixTilt (tiltPrefix P j) ω).card:=tiltN_prefixMask ω j
  have hs:tiltS ω j=∑i∈prefixTilt (tiltPrefix P j) ω,Real.log i.val:=by
    unfold tiltS prefixTilt tiltPrefix tiltAt
    rw [filter_filter]
  refine ⟨?_,?_,?_⟩
  · simpa only [tiltY,he] using hcross.1
  · simpa only [tiltY,he] using H.1
  · have hh: tiltS ω j≤crossMassConstant L*Real.exp (j:ℝ):=
      (div_le_iff₀ (Real.exp_pos _)).mp H.2
    rwa [hs] at hh

theorem tiltPrefix_prod {T j:ℕ} (hj:j≤T) :
    (∏ i∈tiltPrefix (lowerPrimes T) j,(1+1/(i.val:ℝ))) =
      ∏ p∈lowerPrimes j,(1+1/(p:ℝ)) := by
  have he:(tiltPrefix (lowerPrimes T) j).image Subtype.val=lowerPrimes j:=by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      exact mem_image.mpr ⟨⟨p,lowerPrimes_mono hj h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  conv_rhs=>rw [←he,prod_image Subtype.val_injective.injOn]

theorem crossingMask_likelihood_lower {T:ℕ} {B L c:ℝ} (hB:Real.log 2<B) (hL:0≤L)
    (hc:0≤c) (hprod:∀j:ℕ,c*Real.exp (j:ℝ)≤∏p∈lowerPrimes j,(1+1/(p:ℝ)))
    {j:ℕ} (hj:j≤T) {A:Finset (lowerPrimes T)} (hA:A∈crossingMasks (lowerPrimes T) B L j) :
    c*Real.exp (-B-Real.log 2*L)≤likelihoodFactor (lowerPrimes T) (tiltPrefix (lowerPrimes T) j) A := by
  have H:=crossingMask_controls hB hL hA
  have hp:=hprod j
  rw [←tiltPrefix_prod hj] at hp
  apply le_trans _ (likelihoodFactor_exp_lower _ _ _ c j hc hp)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [H.2.1])) hc

theorem crossingMask_occupancy_bound {P:Finset ℕ} (hp:∀i:P,i.val.Prime)
    {B L:ℝ} (hB:Real.log 2<B) (hL:0≤L)
    {j:ℕ} {A:Finset P} (hA:A∈crossingMasks P B L j) :
    occupancy (maskProduct A)≤(4+crossMassConstant L/Real.log 2)*Real.exp (-B) := by
  have H:=crossingMask_controls hB hL hA
  have ha:0<Real.log 2:=Real.log_pos (by norm_num)
  have hC:=crossMassConstant_nonneg hL
  have hE:1≤Real.exp (j:ℝ):=Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have hN:1+(∑i∈A,Real.log i.val)/Real.log 2≤
      (4+crossMassConstant L/Real.log 2)*Real.exp (j:ℝ) := by
    have hs:=div_le_div_of_nonneg_right H.2.2 ha.le
    rw [mul_div_right_comm] at hs
    nlinarith
  calc
    _ ≤ (1+(∑i∈A,Real.log i.val)/Real.log 2)/(2:ℝ)^A.card := occupancy_mask_bound hp A
    _ ≤ ((4+crossMassConstant L/Real.log 2)*Real.exp (j:ℝ))/(2:ℝ)^A.card :=
      div_le_div_of_nonneg_right hN (by positivity)
    _ = (4+crossMassConstant L/Real.log 2)*Real.exp (- (Real.log 2*(A.card:ℝ)-(j:ℝ))) := by
      rw [mul_div_assoc,←Real.exp_log (by norm_num:0<(2:ℝ)),←Real.exp_nat_mul,←Real.exp_sub,Real.log_exp]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [H.1]))
      (by positivity)

theorem occupancyLaw_linear_lower (e:ℕ≃Nat.Primes) (hQ:MertensRecipQuant) :
    ∃ c:ℝ,0<c ∧ ∀ z:ℝ,0<z→z<1→c*z≤cdf (occupancyLaw e) z := by
  obtain ⟨L,hL,hgood⟩:=tilted_good_cross hQ
  obtain ⟨c,hc,hprod⟩:=lower_likelihood_product hQ
  let A:=4+crossMassConstant L/Real.log 2
  have ha:0<Real.log 2:=Real.log_pos (by norm_num)
  have hA:4≤A:=by dsimp [A];have H:=div_nonneg (crossMassConstant_nonneg hL) ha.le;linarith
  have hAp:0<A:=by linarith
  refine ⟨c*Real.exp (-Real.log 2*L)/(4*A),by positivity,?_⟩
  intro z hz hz1
  let B:=Real.log (A/z)
  have hB:Real.log 2<B:=by
    apply Real.log_lt_log (by norm_num)
    apply (lt_div_iff₀ hz).mpr
    linarith
  obtain ⟨T,hT⟩:=hgood B hB
  have hp:∀p∈lowerPrimes T,p.Prime:=fun _ hp=>(mem_logPrimes.mp hp).1
  let K:=c*Real.exp (-B-Real.log 2*L)
  have hK:0≤K:=by positivity
  have hc' : K*eventProb (goodCross (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B L T)≤
      eventProb (univ.filter (fun ω:PrimeBits (lowerPrimes T)=>
        selectedIndices ω∈crossingFullMasks (lowerPrimes T) B L T)) := by
    apply crossing_stopped_compare _ (fun i=> (hp i.val i.property).pos) _ _ _ _
    intro j hj G hG
    exact crossingMask_likelihood_lower hB hL hc.le hprod hj hG
  have hBexp:Real.exp (-B)=z/A:=by
    rw [Real.exp_neg,Real.exp_log (by positivity:A/z>0)]
    field_simp
  have hmask : ∀ F∈crossingFullMasks (lowerPrimes T) B L T,∃G⊆F,occupancy (maskProduct G)≤z := by
    intro F hF
    obtain ⟨j,hj,hG⟩:=hF
    refine ⟨tiltPrefix (lowerPrimes T) j∩F,inter_subset_right,?_⟩
    have H:=crossingMask_occupancy_bound (fun i=>(hp i.val i.property)) hB hL hG
    change occupancy (maskProduct (tiltPrefix (lowerPrimes T) j∩F))≤A*Real.exp (-B) at H
    rw [hBexp] at H
    convert H using 1
    field_simp
  have hCDF:=cdf_lower_from_mask_event e (lowerPrimes T) hp
    (crossingFullMasks (lowerPrimes T) B L T) z hmask
  rw [←cdf_eq_real] at hCDF
  have H : K/4≤cdf (occupancyLaw e) z := by
    exact (by have HH:=mul_le_mul_of_nonneg_left hT hK; simpa [div_eq_mul_inv] using HH :
      K/4≤K*eventProb (goodCross (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B L T)).trans (hc'.trans hCDF)
  have he : K/4=c*Real.exp (-Real.log 2*L)/(4*A)*z := by
    unfold K
    rw [show -B-Real.log 2*L=-B+(-(Real.log 2*L)) by ring,Real.exp_add,hBexp]
    field_simp
  rwa [he] at H

/-- Literal quantitative improvement of the lower side of Hall--Tenenbaum's
distribution bound, with the three dyadic endpoint conventions. -/
theorem tenenbaum_occupancy_linear_lower
    (hQ:MertensRecipQuant) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    ∃ ν:ℝ→ℝ,Continuous ν ∧ Monotone ν ∧
      Tendsto ν atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 1) ∧
      (∀ z,Tendsto (realDistributionCount lowerDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount upperDyadicRatio z) atTop (𝓝 (ν z)) ∧
        Tendsto (realDistributionCount openDyadicRatio z) atTop (𝓝 (ν z))) ∧
      ∃ c:ℝ,0<c ∧ ∀z:ℝ,0<z→z<1→c*z≤ν z := by
  let e:=primeEnumeration
  have H:=tenenbaum_occupancy_continuity_for_model e hQ splitAverage hC hM hSmall
  refine ⟨cdf (occupancyLaw e),H.1,monotone_cdf _,tendsto_cdf_atBot _,tendsto_cdf_atTop _,?_,occupancyLaw_linear_lower e hQ⟩
  intro z
  exact ⟨realDistributionCount_limit (H.2 z),
    realDistributionCount_limit (cdf_count_limit upperDyadicRatio (occupancyLaw e)
      (upper_bounded_lip_law e splitAverage hC hM) z H.1.continuousAt),
    realDistributionCount_limit (cdf_count_limit openDyadicRatio (occupancyLaw e)
      (open_bounded_lip_law e splitAverage hC hM) z H.1.continuousAt)⟩

#print axioms occupancyLaw_linear_lower
#print axioms tenenbaum_occupancy_linear_lower
end
end Occupancy

