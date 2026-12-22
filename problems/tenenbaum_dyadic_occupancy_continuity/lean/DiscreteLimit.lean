module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.SmoothLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic

@[expose] public section

open Finset Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

variable {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [Countable β] in
theorem finite_set_integral (μ:Measure β) [IsFiniteMeasure μ] (A:Finset β)
    (f:β→ℝ) (hf:Integrable f μ) :
    (∫ x in (A:Set β),f x ∂μ)=∑ x∈A,μ.real {x}*f x := by
  classical
  have he : (A:Set β)=⋃ x∈A,({x}:Set β) := by ext x; simp
  rw [he,integral_biUnion_finset]
  · simp [Measure.real]
  · intro i _; exact measurableSet_singleton i
  · intro i _ j _ hij; exact Set.disjoint_singleton.mpr hij
  · intro i _; exact hf.integrableOn

omit [Countable β] in
theorem finite_mass_sum (μ:Measure β) [IsFiniteMeasure μ] (A:Finset β) :
    μ.real (A:Set β)=∑ x∈A,μ.real {x} := by
  have H := finite_set_integral μ A (fun _=>1) (integrable_const 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at H
  exact H

theorem finite_mass_approx (μ:Measure β) [IsProbabilityMeasure μ] (ε:ℝ) (hε:0<ε) :
    ∃ A:Finset β,μ.real ((A:Set β)ᶜ)<ε := by
  have H := lintegral_countable' (μ:=μ) (fun _=> (1:ENNReal))
  simp only [lintegral_const,measure_univ,mul_one,one_mul] at H
  have HS : Summable (fun x:β=>μ.real {x}) :=
    ENNReal.summable_toReal (by rw [←H]; simp)
  have HT : (∑' x:β,μ.real {x})=1 := by
    simp only [measureReal_def]
    rw [←ENNReal.tsum_toReal_eq (fun _=>measure_ne_top μ _),←H]
    simp
  have HH := HS.hasSum
  rw [HT] at HH
  have he : ∀ᶠ A:Finset β in atTop, 1-ε < ∑ x∈A,μ.real {x} :=
    HH.eventually (lt_mem_nhds (by linarith : 1-ε<1))
  obtain ⟨A,hA⟩:=he.exists
  refine ⟨A,?_⟩
  rw [measureReal_compl A.finite_toSet.measurableSet,probReal_univ,finite_mass_sum]
  linarith

theorem discrete_integral_limit (μ:Measure β) [IsProbabilityMeasure μ]
    (ν : ℕ→Measure β) [∀ N,IsProbabilityMeasure (ν N)]
    (hν:∀ x:β,Tendsto (fun N=>(ν N).real {x}) atTop (𝓝 (μ.real {x})))
    (f:β→ℝ) (B:ℝ) (hB:0<B) (hf:∀ x, |f x|≤B) :
    Tendsto (fun N=>∫ x,f x ∂ν N) atTop (𝓝 (∫ x,f x ∂μ)) := by
  have hmeas : Measurable f := measurable_of_countable f
  have hI : ∀ (ρ:Measure β) [IsProbabilityMeasure ρ], Integrable f ρ :=
    fun ρ _=>Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hf))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A,hA⟩:=finite_mass_approx μ (ε/(4*B)) (by positivity)
  have ha := A.finite_toSet.measurableSet
  have hsum : Tendsto (fun N=>∑ x∈A,(ν N).real {x}*f x) atTop
      (𝓝 (∑ x∈A,μ.real {x}*f x)) :=
    tendsto_finsetSum _ (fun x _=>(hν x).mul tendsto_const_nhds)
  have hmass : Tendsto (fun N=>∑ x∈A,(ν N).real {x}) atTop
      (𝓝 (∑ x∈A,μ.real {x})) := tendsto_finsetSum _ (fun x _=>hν x)
  have he1 : ∀ᶠ N in atTop,
      |(∫ x in (A:Set β),f x ∂ν N)-(∫ x in (A:Set β),f x ∂μ)| < ε/4 := by
    simp_rw [finite_set_integral _ A f (hI _)]
    filter_upwards [hsum.eventually (Metric.ball_mem_nhds _ (show 0<ε/4 by positivity))] with N hN
    simpa only [Metric.mem_ball,Real.dist_eq] using hN
  have he2 : ∀ᶠ N in atTop,(ν N).real ((A:Set β)ᶜ)<ε/(2*B) := by
    have H := (tendsto_const_nhds.sub hmass : Tendsto
      (fun N=>1-∑ x∈A,(ν N).real {x}) atTop (𝓝 (1-∑ x∈A,μ.real {x})))
    have hh : 1-∑ x∈A,μ.real {x}<ε/(2*B) := by
      rw [←finite_mass_sum,←probReal_univ (μ:=μ),←measureReal_compl ha]
      exact hA.trans (div_lt_div_of_pos_left hε (by positivity) (by linarith))
    filter_upwards [H.eventually (gt_mem_nhds hh)] with N hN
    rw [measureReal_compl ha,probReal_univ,finite_mass_sum]
    exact hN
  obtain ⟨N0,hN0⟩:=eventually_atTop.mp (he1.and he2)
  refine ⟨N0,fun N hN=>?_⟩
  obtain ⟨h1,h2⟩:=hN0 N hN
  have htail (ρ:Measure β) [IsProbabilityMeasure ρ] :
      |∫ x in ((A:Set β)ᶜ),f x ∂ρ|≤B*ρ.real ((A:Set β)ᶜ) := by
    have H := norm_integral_le_of_norm_le_const (μ:=ρ.restrict ((A:Set β)ᶜ)) (f:=f)
        (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hf))
    simpa [Real.norm_eq_abs,measureReal_restrict_apply MeasurableSet.univ] using H
  have htail1:=htail (ν N)
  have htail2:=htail μ
  have hsplit1:=integral_add_compl ha (hI (ν N))
  have hsplit2:=integral_add_compl ha (hI μ)
  rw [Real.dist_eq,←hsplit1,←hsplit2]
  rw [abs_lt]
  obtain ⟨l1,u1⟩:=abs_lt.mp h1
  obtain ⟨l2,u2⟩:=abs_le.mp htail1
  obtain ⟨l3,u3⟩:=abs_le.mp htail2
  have H2 : B*(ν N).real ((A:Set β)ᶜ)<ε/2 := by
    have H := mul_lt_mul_of_pos_left h2 hB
    convert H using 1
    field_simp
  have H3 : B*μ.real ((A:Set β)ᶜ)<ε/4 := by
    have H := mul_lt_mul_of_pos_left hA hB
    convert H using 1
    field_simp
  constructor <;> linarith

#print axioms discrete_integral_limit
end
end Occupancy
