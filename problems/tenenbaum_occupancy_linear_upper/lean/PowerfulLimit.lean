module
public import problems.tenenbaum_occupancy_linear_upper.lean.PowerfulProbability
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMaskBridge
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerMeans
public import Mathlib.MeasureTheory.Measure.Continuity
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory Set unitInterval ErdosHall
open scoped ENNReal BigOperators Topology
namespace Occupancy
noncomputable section

theorem baselineProduct_eq_mask (P:Finset ℕ) (v:P→ℕ) :
    baselineProduct P v=maskProduct (selectedExp v) := by
  classical
  unfold baselineProduct smoothModel maskProduct selectedExp baselineExp
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : 0<v i <;> simp [h]

theorem finite_geom_upper_from_bits (P:Finset ℕ) (hp:∀ i : ↥P,i.val.Prime) (C z:ℝ)
    (hC:0≤C) (hz:0<z)
    (hs : ∀ t:ℝ,0<t→eventProb (Finset.univ.filter
      (fun ω:PrimeBits P=>occupancy (maskProduct (selectedIndices ω))≤t))≤C*t) :
    (powerGeom P (fun i=>(hp i).two_le)).real
      {v|occupancy (smoothModel (fun i:P=>i.val) v)≤z} ≤ C*z*powerTauConstant := by
  apply finite_geom_upper_from_baseline P hp C z hC hz
  intro t ht
  simp_rw [baselineProduct_eq_mask]
  change (geometricPrimeModel (fun i:P=>i.val) (fun i=>(hp i).two_le)).real
    {v|selectedExp v ∈ {A:Finset P|occupancy (maskProduct A)≤t}}≤_
  rw [finite_mask_event]
  exact hs t ht

def upperGridCutoff (j:ℕ) : ℕ := ⌊Real.exp (Real.exp (j:ℝ))⌋₊

theorem lowerPrimes_eq_grid (j:ℕ) : lowerPrimes j=(upperGridCutoff j).primesLE := by
  ext p
  rw [lowerPrimes,mem_logPrimes,Nat.mem_primesLE]
  constructor
  · rintro ⟨hp,hl⟩
    exact ⟨(Nat.le_floor_iff (Real.exp_pos _).le).mpr ((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hl),hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨hp,(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (Real.exp_pos _).le).mp h)⟩

theorem upperGridCutoff_mono : Monotone upperGridCutoff :=
  fun _ _ h=>Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast h)))

theorem upperGridCutoff_unbounded : Tendsto upperGridCutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop))

theorem cutoff_upper_from_bits (e:ℕ≃Nat.Primes) (j:ℕ) (C z:ℝ)
    (hC:0≤C) (hz:0<z)
    (hs : ∀ t:ℝ,0<t→eventProb (Finset.univ.filter
      (fun ω:PrimeBits (lowerPrimes j)=>occupancy (maskProduct (selectedIndices ω))≤t))≤C*t) :
    (fullModel e).real {v|cutoffOccupancy e (upperGridCutoff j) v≤z} ≤ C*z*powerTauConstant := by
  let P:=(upperGridCutoff j).primesLE
  have hsgen (Q:Finset ℕ) (he:lowerPrimes j=Q) : ∀ t:ℝ,0<t→eventProb (Finset.univ.filter
      (fun ω:PrimeBits Q=>occupancy (maskProduct (selectedIndices ω))≤t))≤C*t := by
    subst Q
    exact hs
  have hs' := hsgen P (lowerPrimes_eq_grid j)
  have H := finite_geom_upper_from_bits P
    (fun i=>Nat.prime_of_mem_primesLE i.property) C z hC hz hs'
  let μ:=powerGeom P (fun i=>(Nat.prime_of_mem_primesLE i.property).two_le)
  let r:=primeRestrict e P (fun _ hp=>Nat.prime_of_mem_primesLE hp)
  have he : (fullModel e).map r=μ := geometric_restrict_law _ _ _
  have E : {v|cutoffOccupancy e (upperGridCutoff j) v≤z} =
      r ⁻¹' {w|occupancy (smoothModel (fun i:P=>i.val) w)≤z} := by
    ext v
    change cutoffOccupancy e (upperGridCutoff j) v≤z ↔ occupancy (smoothModel (fun i:P=>i.val) (r v))≤z
    unfold cutoffOccupancy
    rw [cutoffModel_eq_smoothModel]
  rw [E,measureReal_def,←Measure.map_apply (measurable_primeRestrict _ _ _) MeasurableSet.of_discrete,he,←measureReal_def]
  exact H

theorem full_model_linear_upper (e:ℕ≃Nat.Primes) (C z:ℝ)
    (hC:0≤C) (hz:0<z)
    (hs : ∀ (j:ℕ) (t:ℝ),0<t→eventProb (Finset.univ.filter
      (fun ω:PrimeBits (lowerPrimes j)=>occupancy (maskProduct (selectedIndices ω))≤t))≤C*t) :
    (fullModel e).real {v|limitOccupancy e v≤z} ≤ C*powerTauConstant*z := by
  let μ:=fullModel e
  have hbound (t:ℝ) (ht:z<t) : μ.real {v|limitOccupancy e v≤z}≤C*t*powerTauConstant := by
    let A : ℕ→Set (ℕ→ℕ) := fun j=>{v|cutoffOccupancy e (upperGridCutoff j) v≤t}
    have hmono : Monotone A := by
      intro i j hij v hv
      exact ((cutoffOccupancy_anti e v) (upperGridCutoff_mono hij)).trans hv
    have hsub : {v|limitOccupancy e v≤z} ⊆ ⋃ j,A j := by
      intro v hv
      have hh : limitOccupancy e v<t := lt_of_le_of_lt hv ht
      have H := ((cutoffOccupancy_tendsto e v).comp upperGridCutoff_unbounded).eventually (gt_mem_nhds hh)
      obtain ⟨j,hj⟩ := eventually_atTop.mp H
      exact Set.mem_iUnion.mpr ⟨j,(hj j le_rfl).le⟩
    apply (measureReal_mono hsub).trans
    have H := tendsto_measure_iUnion_atTop (μ:=μ) hmono
    have hreal : Tendsto (fun j=>μ.real (A j)) atTop (𝓝 (μ.real (⋃ j,A j))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp H
    exact le_of_tendsto' hreal (fun j=>cutoff_upper_from_bits e j C t hC (hz.trans ht) (hs j))
  apply le_of_forall_pos_le_add
  intro ε hε
  let t:=z+ε/(C*powerTauConstant+1)
  have hK : 0≤C*powerTauConstant:=mul_nonneg hC powerTauConstant_pos.le
  have ht:z<t := by dsimp [t]; linarith [div_pos hε (show 0<C*powerTauConstant+1 by linarith)]
  have H := hbound t ht
  have H' : C*powerTauConstant*(ε/(C*powerTauConstant+1))≤ε := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  dsimp [t] at H
  nlinarith

#print axioms full_model_linear_upper
end
end Occupancy

