module

public import problems.steinerberger_distance_variance.lean.PublishedInputs

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Minimize among *Lebesgue-measurable* sets, not just Borel sets: completion of
Euclidean Haar volume, all finite positive volumes, and extended actual distance-pair variance. -/
def IsLebesgueMinimizer (S : Set E) : Prop :=
  NullMeasurableSet S volume ∧ volume S ≠ 0 ∧ volume S ≠ ⊤ ∧
  ∀ T : Set E, NullMeasurableSet T volume → volume T = volume S →
    extendedNormalizedVariance S ≤ extendedNormalizedVariance T

lemma ext_variance_congr {S T:Set E} (h:S =ᵐ[(volume:Measure E)] T) :
    extendedNormalizedVariance S=extendedNormalizedVariance T := by
  simp only [extendedNormalizedVariance,ProbabilityTheory.cond,measure_congr h,Measure.restrict_congr_set h]

theorem lebesgue_minimizer_iff_borel_rep (S B:Set E) (hB:MeasurableSet B)
    (h:S =ᵐ[(volume:Measure E)] B) : IsLebesgueMinimizer S ↔ IsExtendedMinimizer B := by
  have hm := measure_congr h
  have hv := ext_variance_congr h
  constructor
  · rintro ⟨_,hn,hf,H⟩
    refine ⟨hB,hm ▸ hn,hm ▸ hf,?_⟩
    intro T ht hT
    exact hv ▸ H T ht.nullMeasurableSet (hT.trans hm.symm)
  · rintro ⟨_,hn,hf,H⟩
    refine ⟨⟨B,hB,h⟩,hm ▸ hn,hm ▸ hf,?_⟩
    intro T hT hTS
    obtain ⟨C,hC,hTC⟩ := hT
    have H' := H C hC ((measure_congr hTC).symm.trans (hTS.trans hm))
    rwa [hv,ext_variance_congr hTC]

lemma translateDomain_ae_congr_haar (S T : Set E) (z:E)
    (h : S =ᵐ[(volume:Measure E)] T) :
    translateDomain S z =ᵐ[(volume:Measure E)] translateDomain T z := by
  have eqU (U : Set E) (x:E) : x ∈ translateDomain U z ↔ x-z ∈ U := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x-z,hx,sub_add_cancel _ _⟩
  have H := (measurePreserving_sub_right (volume : Measure E) z).quasiMeasurePreserving.ae h
  filter_upwards [H] with x hx
  exact (eqU S x).trans (hx.trans (eqU T x).symm)

/-- Borel-to-Lebesgue completion of a classification theorem. Convex representatives
need not be separately assumed measurable. -/
theorem shape_classification_completion (v : ℝ)
    (h : (∃ S : Set E, volume S = ENNReal.ofReal v ∧ IsExtendedMinimizer S) ∧
    ∀ S : Set E, IsExtendedMinimizer S →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[volume] S) :
    (∃ S : Set E, volume S = ENNReal.ofReal v ∧ IsLebesgueMinimizer S) ∧
    ∀ S : Set E, IsLebesgueMinimizer S →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set E, Convex ℝ K → ¬ K =ᵐ[volume] S := by
  constructor
  · obtain ⟨B,hv,hB⟩ := h.1
    exact ⟨B,hv,(lebesgue_minimizer_iff_borel_rep B B hB.1 .rfl).mpr hB⟩
  · intro S hS
    obtain ⟨B,hB,heq⟩ := hS.1
    obtain ⟨z,a,b,ha,hab,hc,hNC⟩ := h.2 B ((lebesgue_minimizer_iff_borel_rep S B hB heq).mp hS)
    exact ⟨z,a,b,ha,hab,(translateDomain_ae_congr_haar S B z heq).trans hc,
      fun K hK hKS => hNC K hK (hKS.trans heq)⟩

/-- Final geometric probability theorem at the source's exact normalization and admissible
class. The two displayed literature inputs are the *only* mathematical premises beyond
the dimension and volume and choice of a unit direction. -/
theorem steinerberger_lebesgue_shape (d : ℕ) (hd : 5 ≤ d) (v : ℝ) (hv : 0 < v)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖=1)
    (frank_matzke : ConcaveOn ℝ (Ioi 0) (unitSpherePotential e))
    (lavault : ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=EuclideanSpace ℝ (Fin d)) r ((1+r^d)^((d:ℝ)⁻¹))) <
      normalizedDistanceVariance (closedBall (0:EuclideanSpace ℝ (Fin d)) 1)) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), volume S = ENNReal.ofReal v ∧ IsLebesgueMinimizer S) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsLebesgueMinimizer S →
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S :=
  shape_classification_completion v (steinerberger_shape_from_published d hd v hv e he frank_matzke lavault)

end DistanceVariance
#print axioms DistanceVariance.lebesgue_minimizer_iff_borel_rep
#print axioms DistanceVariance.steinerberger_lebesgue_shape
