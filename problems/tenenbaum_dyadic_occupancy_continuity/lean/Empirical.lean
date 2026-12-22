module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.DiscreteLimit
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ActivationCore
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical
namespace Occupancy
noncomputable section

def empirical {β:Type*} [MeasurableSpace β] (v:ℕ→β) (N:ℕ) : Measure β :=
  (Measure.uniformOfFinset (Icc 1 (N+1))).map v

instance empirical_prob {β:Type*} [MeasurableSpace β] (v:ℕ→β) (N:ℕ) :
    IsProbabilityMeasure (empirical v N) := by
  constructor
  unfold empirical
  rw [Measure.map_apply (measurable_of_countable v) MeasurableSet.univ]
  simp [Measure.uniformOfFinset_apply, Nat.card_Icc,ENNReal.div_self]

theorem empirical_singleton {β:Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (v:ℕ→β) (N:ℕ) (b:β) :
    (empirical v N).real {b} =
      (((Icc 1 (N+1)).filter (fun n=>v n=b)).card:ℝ)/(N+1:ℝ) := by
  classical
  unfold empirical Measure.real
  rw [Measure.map_apply (measurable_of_countable v) (measurableSet_singleton b),
    Measure.uniformOfFinset_apply,ENNReal.toReal_div]
  simp [Nat.card_Icc,ENNReal.toReal_add]

theorem empirical_integral {β:Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (v:ℕ→β) (N:ℕ) (f:β→ℝ) :
    (∫ x,f x ∂empirical v N) =
      (∑ n∈Icc 1 (N+1),f (v n))/(N+1:ℝ) := by
  unfold empirical
  rw [integral_map (measurable_of_countable v).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
  unfold Measure.uniformOfFinset
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    rw [←Finset.mul_sum]
    simp [div_eq_mul_inv,mul_comm]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem geometric_model_singleton {ι:Type*} [Fintype ι]
    (p:ι→ℕ) (hp:∀ i,2≤p i) (k:ι→ℕ) :
    (geometricPrimeModel p hp).real {k} = ∏ i,(1-1/(p i:ℝ))/(p i:ℝ)^(k i) := by
  classical
  unfold geometricPrimeModel
  rw [Measure.infinitePi_eq_pi,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [←measureReal_def,geometric_singleton_real,one_div_pow]
  ring

def smoothPart {ι:Type*} [Fintype ι] (p:ι→ℕ) (n:ℕ) : ℕ :=
  ∏ i,p i^(n.factorization (p i))

def smoothModel {ι:Type*} [Fintype ι] (p:ι→ℕ) (k:ι→ℕ) : ℕ :=
  ∏ i,p i^(k i)

/-- Any bounded test function of a fixed finite smooth part has the limiting
expectation in the independent geometric prime-exponent model. -/
theorem finite_smooth_law {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ι→ℕ) (hp:∀ i,(p i).Prime) (hinj:Function.Injective p)
    (f:ℕ→ℝ) (B:ℝ) (hB:0<B) (hf:∀ n,|f n|≤B) :
    Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,f (smoothPart p n))/(N:ℝ)) atTop
      (𝓝 (∫ k,f (smoothModel p k) ∂geometricPrimeModel p (fun i=>(hp i).two_le))) := by
  let v : ℕ→ι→ℕ := fun n i=>n.factorization (p i)
  let μ := geometricPrimeModel p (fun i=>(hp i).two_le)
  have H := discrete_integral_limit μ (empirical v) (fun k=>?_) (fun k=>f (smoothModel p k)) B hB
    (fun k=>hf _)
  · simp_rw [empirical_integral] at H
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa [v,smoothPart,smoothModel,μ] using H)
  · rw [show μ.real {k} = ∏ i,(1-1/(p i:ℝ))/(p i:ℝ)^(k i) from geometric_model_singleton p _ k]
    simp_rw [empirical_singleton]
    have Hk := (valuation_pattern_density p hp hinj k).comp (tendsto_add_atTop_nat 1)
    have he : ∀ n:ℕ,v n=k ↔ ∀ i,n.factorization (p i)=k i := by
      intro n
      exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩
    simpa [Function.comp_def,he] using Hk

#print axioms finite_smooth_law
end
end Occupancy
