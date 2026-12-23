module
public import problems.erdos_prime_occupation.lean.Cutoff
public import problems.erdos_prime_occupation.lean.HalfNormalBridge
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset ErdosHall
open scoped ENNReal Topology BigOperators Classical
namespace PrimeOccupation
noncomputable section

def maskMeasure (N:ℕ) : Measure (Occupancy.PrimeBits (modelPrimes N)) :=
  Measure.uniformOfFinset Finset.univ

instance modelBitsNonempty (N:ℕ) : Nonempty (Occupancy.PrimeBits (modelPrimes N)) :=
  ⟨fun i=>⟨0, (mem_modelPrimes.mp i.property).1.pos⟩⟩

instance maskMeasureProbability (N:ℕ) : IsProbabilityMeasure (maskMeasure N) := by
  constructor
  rw [maskMeasure,Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,Finset.filter_true]
  apply ENNReal.div_self
  · exact_mod_cast Finset.card_ne_zero.mpr (Finset.univ_nonempty :
        (Finset.univ : Finset (Occupancy.PrimeBits (modelPrimes N))).Nonempty)
  · exact ENNReal.natCast_ne_top _

def modelNormalized (N:ℕ) (ω:Occupancy.PrimeBits (modelPrimes N)) : ℝ :=
  (modelOccupation N ω:ℝ)/Real.sqrt N

def normalizedModelMeasure (N:ℕ) : Measure ℝ :=
  (maskMeasure N).map (modelNormalized N)

theorem modelNormalized_measurable (N:ℕ) : Measurable (modelNormalized N) :=
  measurable_of_countable _

instance normalizedModelProbability (N:ℕ) : IsProbabilityMeasure (normalizedModelMeasure N) :=
  by unfold normalizedModelMeasure; infer_instance

theorem normalizedModel_support (N:ℕ) : ∀ᵐx ∂normalizedModelMeasure N,0≤x := by
  rw [normalizedModelMeasure,ae_map_iff (modelNormalized_measurable N).aemeasurable
    (measurableSet_Ici (a:=0))]
  exact Eventually.of_forall fun ω=>by unfold modelNormalized; positivity

theorem normalizedModel_integrable (N k:ℕ) :
    Integrable (fun x:ℝ=>x^(2*k)) (normalizedModelMeasure N) := by
  rw [normalizedModelMeasure,integrable_map_measure (by fun_prop) (modelNormalized_measurable N).aemeasurable]
  exact Integrable.of_finite

theorem normalizedModel_cdf (N:ℕ) (t:ℝ) :
    (normalizedModelMeasure N).real (Iic t)=modelOccupationCDF N t := by
  rw [normalizedModelMeasure,measureReal_def,Measure.map_apply
    (modelNormalized_measurable N) measurableSet_Iic,maskMeasure,Measure.uniformOfFinset_apply,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rfl

theorem normalizedModel_moment (N k:ℕ) :
    (∫ x,x^(2*k) ∂normalizedModelMeasure N) =
      (∑ ω : Occupancy.PrimeBits (modelPrimes N), (modelNormalized N ω)^(2*k)) /
        Fintype.card (Occupancy.PrimeBits (modelPrimes N)) := by
  rw [normalizedModelMeasure,integral_map (modelNormalized_measurable N).aemeasurable (by fun_prop),
    integral_fintype Integrable.of_finite]
  simp only [maskMeasure,measureReal_def,Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ _),ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,Finset.card_univ]
  rw [div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _=>mul_comm _ _

theorem modelHalfNormal_of_evenMoments
    (hMom:∀k,Tendsto (fun N:ℕ=>
      (∑ ω : Occupancy.PrimeBits (modelPrimes N),(modelNormalized N ω)^(2*k)) /
        Fintype.card (Occupancy.PrimeBits (modelPrimes N))) atTop (𝓝 (evenGaussMoment k))) :
    ModelHalfNormalLaw := by
  have H := even_moments_half_normal normalizedModelMeasure normalizedModel_support
    normalizedModel_integrable (fun k=>by simpa only [normalizedModel_moment] using hMom k)
  intro t
  simpa only [normalizedModel_cdf,halfNormalCDF] using H t

#print axioms modelHalfNormal_of_evenMoments
end
end PrimeOccupation
