module

public import problems.erdos_divisor_gap_ratio_continuity.lean.SmoothTransfer
public import problems.erdos_divisor_gap_ratio_continuity.lean.PositiveLaw

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
namespace GapRatio
noncomputable section
open Occupancy

/-- Uniform fractional contraction upon inserting any previously absent prime. -/
def UniformPrimeContract (Q:ℕ→ℝ) (c:ℕ→ℝ) : Prop :=
  ∀ n p:ℕ,0<n → p.Prime → n.Coprime p → Q (n*p)≤(1-c p)*Q n

theorem cutoffStat_exp_anti (Q:ℕ→ℝ)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (e:ℕ≃Nat.Primes) (v w:ℕ→ℕ) (h:∀ i,v i≤w i) (y:ℕ) :
    cutoffStat Q e y w≤cutoffStat Q e y v := by
  apply hanti _ _ (cutoffModel_pos _ _ _) (cutoffModel_pos _ _ _)
  unfold cutoffModel
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have H := Nat.prime_of_mem_primesLE hp
  rw [exponentAt_prime e v p H,exponentAt_prime e w p H]
  exact pow_dvd_pow _ (h _)

theorem limitStat_exp_anti (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (e:ℕ≃Nat.Primes) (v w:ℕ→ℕ) (h:∀ i,v i≤w i) :
    limitStat Q e w≤limitStat Q e v :=
  le_of_tendsto_of_tendsto' (cutoffStat_tendsto Q hQ hanti e w)
    (cutoffStat_tendsto Q hQ hanti e v) (cutoffStat_exp_anti Q hanti e v w h)

theorem limitStat_insert_strict (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (c:ℕ→ℝ) (hc:∀ p,p.Prime → 0<c p) (hcon:UniformPrimeContract Q c)
    (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (i:ℕ) (hvi:v i=0)
    (hz:0<limitStat Q e v) :
    limitStat Q e (insertExponent v i)<limitStat Q e v := by
  let p:ℕ:=(e i).val
  have hp:p.Prime := (e i).property
  have hbound : ∀ᶠ y:ℕ in atTop,
      cutoffStat Q e y (insertExponent v i)≤(1-c p)*cutoffStat Q e y v := by
    filter_upwards [eventually_ge_atTop p] with y hy
    unfold cutoffStat
    rw [cutoff_insert e v i y hvi hy]
    exact hcon _ _ (cutoffModel_pos _ _ _) hp (cutoff_absent_coprime e v i y hvi)
  have H := le_of_tendsto_of_tendsto (cutoffStat_tendsto Q hQ hanti e (insertExponent v i))
    (tendsto_const_nhds.mul (cutoffStat_tendsto Q hQ hanti e v)) hbound
  nlinarith [mul_pos (hc p hp) hz]

theorem finiteStrict_of_contract (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (c:ℕ→ℝ) (hc:∀ p,p.Prime → 0<c p) (hcon:UniformPrimeContract Q c)
    (e:ℕ≃Nat.Primes) (base:ℕ→ℕ) : FiniteStrict (limitStat Q e) base := by
  classical
  intro J v w _ hle hne habsent hz
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
  have hvi:=habsent i hi
  have hiw : ∀ j,insertExponent v i j≤w j := by
    intro j
    by_cases hj:j=i
    · subst j
      simp [insertExponent]
      have H := hle i
      omega
    · simp [insertExponent,hj,hle]
  exact lt_of_le_of_lt (limitStat_exp_anti Q hQ hanti e (insertExponent v i) w hiw)
    (limitStat_insert_strict Q hQ hanti c hc hcon e v i hvi hz)

theorem statLaw_no_atoms (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (hStop:StoppedApprox Q) (c:ℕ→ℝ) (hc:∀ p,p.Prime → 0<c p)
    (hcon:UniformPrimeContract Q c)
    (a:ℝ) (ha:0<a) (hCompare:∀ n:ℕ,0<n → a*upperDyadicRatio n≤Q n)
    (hSmall:SmallRatioBound upperDyadicRatio) (e:ℕ≃Nat.Primes) :
    ∀ z,statLaw Q e {z}=0 := by
  intro z
  by_cases hz:0<z
  · rw [statLaw,Measure.map_apply (limitStat_measurable Q e) (measurableSet_singleton z)]
    exact positive_atom_zero (fun i=>(e i).val) (fun i=>(e i).property.two_le)
      (prime_activation_divergence e) (limitStat Q e) (limitStat_measurable Q e) z hz
      (ae_of_all _ (finiteStrict_of_contract Q hQ hanti c hc hcon e))
  · have h0 := cdf_zero_of_dyadic_lower Q (statLaw Q e)
      (stat_bounded_lip_law Q hQ hanti hStop e) a ha hCompare hSmall
    have hmass := (ofReal_cdf (statLaw Q e) 0).symm
    rw [h0,ENNReal.ofReal_zero] at hmass
    apply le_antisymm _ bot_le
    exact (measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr (le_of_not_gt hz)))).trans_eq hmass

def reflection (x:ℝ) : ℝ := 1-x

def reflectLaw (μ:Measure ℝ) : Measure ℝ := μ.map reflection

instance reflectLaw_probability (μ:Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (reflectLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff ((by unfold reflection; fun_prop : Continuous reflection).measurable.aemeasurable)).2 inferInstance

theorem reflected_law (Q:ℕ→ℝ) (μ:Measure ℝ) (hLaw:BoundedLipLaw Q μ) :
    BoundedLipLaw (fun n=>1-Q n) (reflectLaw μ) := by
  intro f L B hL hB hLip hbound
  have hf : Continuous f := (show LipschitzWith ⟨L,hL⟩ f from
    lipschitzWith_iff_dist_le_mul.mpr (fun x y=>by rw [Real.dist_eq,Real.dist_eq];exact hLip x y)).continuous
  have hm : Measurable reflection := (by unfold reflection;fun_prop: Continuous reflection).measurable
  rw [reflectLaw,integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  have H := hLaw (f∘reflection) L B hL hB (fun x y=>by
    simp only [Function.comp_apply]
    have H := hLip (reflection x) (reflection y)
    unfold reflection at H
    rw [show (1-x)-(1-y)=y-x by ring,abs_sub_comm y x] at H
    exact H) (fun x=>hbound _)
  exact H

theorem reflectLaw_no_atoms (μ:Measure ℝ) (hAtoms:∀ z,μ {z}=0) :
    ∀ z,reflectLaw μ {z}=0 := by
  intro z
  have hm : Measurable reflection := (by unfold reflection;fun_prop:Continuous reflection).measurable
  rw [reflectLaw,Measure.map_apply hm (measurableSet_singleton z)]
  have he : reflection ⁻¹' {z}={1-z} := by
    ext x; simp [reflection]; constructor <;> intro H <;> linarith
  rw [he,hAtoms]

theorem reflected_continuous_distribution (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (hStop:StoppedApprox Q) (c:ℕ→ℝ) (hc:∀ p,p.Prime → 0<c p)
    (hcon:UniformPrimeContract Q c)
    (a:ℝ) (ha:0<a) (hCompare:∀ n:ℕ,0<n → a*upperDyadicRatio n≤Q n)
    (hSmall:SmallRatioBound upperDyadicRatio) (e:ℕ≃Nat.Primes) :
    Continuous (cdf (reflectLaw (statLaw Q e)):ℝ→ℝ) ∧
      ∀ z,Tendsto (distributionCount (fun n=>1-Q n) z) atTop
        (𝓝 (cdf (reflectLaw (statLaw Q e)) z)) := by
  have hatoms:=reflectLaw_no_atoms (statLaw Q e)
    (statLaw_no_atoms Q hQ hanti hStop c hc hcon a ha hCompare hSmall e)
  have hcont:=cdf_continuous_of_no_atoms (reflectLaw (statLaw Q e)) hatoms
  exact ⟨hcont,fun z=>cdf_count_limit _ _ (reflected_law Q _ (stat_bounded_lip_law Q hQ hanti hStop e)) z hcont.continuousAt⟩

end
end GapRatio

#print axioms GapRatio.finiteStrict_of_contract
#print axioms GapRatio.reflected_continuous_distribution

