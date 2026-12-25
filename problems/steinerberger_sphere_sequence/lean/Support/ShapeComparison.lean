module

public import problems.steinerberger_sphere_sequence.lean.Support.EuclideanNegativeType
public import problems.steinerberger_sphere_sequence.lean.Support.MomentChord

@[expose] public section

noncomputable section
namespace DistanceVariance
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- At prescribed mass one and second moment a Euclidean band maximizes mean
distance, provided its mean-distance potential is a concave function of squared
radius. In contrast to `matched_band_mean_distance`, no negative-type or
pair-integrability assumptions are required. The radius and concavity hypotheses
on the potential still need to be discharged geometrically. -/
theorem euclidean_band_mean_distance (μ : Measure E) (S T : Set E)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hband : T = {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b})
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS1 : μ S = 1) (hT1 : μ T = 1)
    (hwS : IntegrableOn (fun x : E => ‖x‖^2) S μ)
    (hwT : IntegrableOn (fun x : E => ‖x‖^2) T μ)
    (hmom : ∫ x in S, ‖x‖^2 ∂μ = ∫ x in T, ‖x‖^2 ∂μ)
    (F : ℝ → ℝ) (hc : ConcaveOn ℝ (Ici 0) F)
    (hprofile : ∀ x : E, F (‖x‖^2) = ∫ y in T, dist x y ∂μ)
    (e : E) (he : ‖e‖ = 1) :
    pairDistance μ S S ≤ pairDistance μ T T := by
  let σ := μ.restrict S
  let τ := μ.restrict T
  have : IsProbabilityMeasure σ := ⟨by simpa [σ] using hS1⟩
  have : IsProbabilityMeasure τ := ⟨by simpa [τ] using hT1⟩
  have i1 (ρ : Measure E) [IsProbabilityMeasure ρ] (h : Integrable (fun x : E => ‖x‖^2) ρ) :
      Integrable (fun x : E => ‖x‖) ρ := by
    refine ((integrable_const (1:ℝ)).add h).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    change ‖‖x‖‖ ≤ 1 + ‖x‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith only [sq_nonneg (‖x‖ - 1/2)]
  have hs : Integrable (fun x : E => ‖x‖) σ := i1 σ hwS
  have ht : Integrable (fun x : E => ‖x‖) τ := i1 τ hwT
  have ij (ρ η : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
      (hρ : Integrable (fun x : E => ‖x‖) ρ) (hη : Integrable (fun x : E => ‖x‖) η) :
      Integrable (fun w : E × E => ‖w.1-w.2‖) (ρ.prod η) :=
    ((hρ.comp_fst η).add (hη.comp_snd ρ)).mono' (by fun_prop)
      (ae_of_all _ fun w => by simpa using norm_sub_le w.1 w.2)
  have iSS := ij σ σ hs hs
  have iTT := ij τ τ ht ht
  have iST := ij σ τ hs ht
  refine matched_band_mean_distance μ S T ha hab hband hS hT (by simp [hS1]) (hS1.trans hT1.symm)
    hwS hwT hmom F hc hprofile ?_ ?_ ?_
  · simpa only [hprofile,dist_eq_norm,IntegrableOn,σ,τ] using iST.integral_prod_left
  · simpa only [hprofile,dist_eq_norm,IntegrableOn,σ,τ] using iTT.integral_prod_left
  · have H := EuclideanNegativeType.euclidean_distance_negative_type σ τ hs ht e he
    rw [integral_prod _ iSS,integral_prod _ iTT,integral_prod _ iST] at H
    simpa only [pairDistance,dist_eq_norm] using H

end DistanceVariance
#print axioms DistanceVariance.euclidean_band_mean_distance
