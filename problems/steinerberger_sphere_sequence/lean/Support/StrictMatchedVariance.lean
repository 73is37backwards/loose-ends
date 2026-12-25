module

public import problems.steinerberger_sphere_sequence.lean.Support.MatchedVariance
public import problems.steinerberger_sphere_sequence.lean.Support.StrictMomentChord

@[expose] public section

noncomputable section
namespace DistanceVariance
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- A weakly concave radial shell potential and strict negative type imply a strict mean-distance
comparison against every different domain with matching volume and centered second moment. -/
theorem euclidean_band_mean_distance_strict_of_weak (μ : Measure E) (S T : Set E)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hband : T = {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b})
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS1 : μ S = 1) (hT1 : μ T = 1)
    (hwS : IntegrableOn (fun x : E => ‖x‖^2) S μ)
    (hwT : IntegrableOn (fun x : E => ‖x‖^2) T μ)
    (hmom : ∫ x in S, ‖x‖^2 ∂μ = ∫ x in T, ‖x‖^2 ∂μ)
    (F : ℝ → ℝ) (hc : ConcaveOn ℝ (Ici 0) F)
    (hprofile : ∀ x : E, F (‖x‖^2) = ∫ y in T, dist x y ∂μ)
    (e : E) (he : ‖e‖ = 1) (hne : ¬ S =ᵐ[μ] T) :
    pairDistance μ S S < pairDistance μ T T := by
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
  have eqT : (fun x : E => ‖x‖^2) ⁻¹' Icc a b = T := hband.symm
  have hfS : IntegrableOn (fun x : E => F (‖x‖^2)) S μ := by
    simpa only [hprofile,dist_eq_norm,IntegrableOn,σ,τ] using iST.integral_prod_left
  have hfT : IntegrableOn (fun x : E => F (‖x‖^2)) T μ := by
    simpa only [hprofile,dist_eq_norm,IntegrableOn,σ,τ] using iTT.integral_prod_left
  have h := band_maximizes_concave_profile μ (fun x : E => ‖x‖^2) (fun x => sq_nonneg _) S a b
    ha hab F hc hS (eqT ▸ hT) (by simp [hS1]) (eqT ▸ (hS1.trans hT1.symm)) hwS (eqT ▸ hwT)
      (eqT ▸ hmom) hfS (eqT ▸ hfT)
  rw [eqT] at h
  simp_rw [hprofile] at h
  change pairDistance μ S T ≤ pairDistance μ T T at h
  have hsne : σ ≠ τ := by
    intro heq
    apply hne
    have H : ∀ᵐ x ∂σ, x ∈ T := heq ▸ ae_restrict_mem hT
    exact ae_eq_of_ae_subset_of_measure_ge ((ae_restrict_iff' hS).mp H)
      (hT1.trans hS1.symm).le hS.nullMeasurableSet (by simp [hT1])
  have H := EuclideanNegativeType.euclidean_strict_negative_type σ τ hs ht e he hsne
  rw [integral_prod _ iSS,integral_prod _ iTT,integral_prod _ iST] at H
  have HH : pairDistance μ S S + pairDistance μ T T < 2*pairDistance μ S T := by
    simpa only [pairDistance,dist_eq_norm] using H
  linarith only [h,HH]

/-- The stronger strict-concavity assumption also suffices. -/
theorem euclidean_band_mean_distance_strict (μ : Measure E) (S T : Set E)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hband : T = {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b})
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS1 : μ S = 1) (hT1 : μ T = 1)
    (hwS : IntegrableOn (fun x : E => ‖x‖^2) S μ)
    (hwT : IntegrableOn (fun x : E => ‖x‖^2) T μ)
    (hmom : ∫ x in S, ‖x‖^2 ∂μ = ∫ x in T, ‖x‖^2 ∂μ)
    (F : ℝ → ℝ) (hc : StrictConcaveOn ℝ (Ici 0) F)
    (hprofile : ∀ x : E, F (‖x‖^2) = ∫ y in T, dist x y ∂μ)
    (e : E) (he : ‖e‖ = 1) (hne : ¬ S =ᵐ[μ] T) :
    pairDistance μ S S < pairDistance μ T T :=
  euclidean_band_mean_distance_strict_of_weak μ S T ha hab hband hS hT hS1 hT1 hwS hwT hmom F
    hc.concaveOn hprofile e he hne

/-- Fixed-moment rigidity needs only weak spherical concavity, including dimension three.
Strong Euclidean negative type is proved from first principles, with no external premise. -/
theorem matched_band_variance_strict_of_weak [Nontrivial E] (S : Set E) (hS : MeasurableSet S)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hS1 : (volume : Measure E) S = 1) (hT1 : volume (radialBand (E := E) a b) = 1)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume) (h0 : ∫ x in S, x = 0)
    (hm : ∫ x in S, ‖x‖^2 = ∫ y in radialBand (E := E) a b, ‖y‖^2)
    (e : E) (he : ‖e‖ = 1)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (hne : ¬ S =ᵐ[(volume : Measure E)] radialBand a b) :
    uniformDistanceVariance (radialBand (E := E) a b) < uniformDistanceVariance S := by
  let T := radialBand (E := E) a b
  let F : ℝ → ℝ := fun t => shellPot a b (Real.sqrt t • e)
  have hc : ConcaveOn ℝ (Ici 0) F := shellPot_concave_of_kernel a b hT1 e he hK
  have hp (x : E) : F (‖x‖^2) = ∫ y in T, dist x y := by
    change shellPot a b (Real.sqrt (‖x‖^2) • e) = shellPot a b x
    apply shellPot_radial
    simp [norm_smul,he,Real.sqrt_sq (norm_nonneg x)]
  have m := euclidean_band_mean_distance_strict_of_weak volume S T ha hab rfl hS (band_meas a b) hS1 hT1 h2
    (band2 a b hT1) hm F hc hp e he hne
  have : IsProbabilityMeasure ((volume : Measure E).restrict S) := ⟨by simpa using hS1⟩
  have : IsProbabilityMeasure ((volume : Measure E).restrict T) := ⟨by simpa [T] using hT1⟩
  have s := centered_pair_variance ((volume : Measure E).restrict S) h2 h0
  have t := centered_pair_variance ((volume : Measure E).restrict T) (band2 a b hT1) (band_center a b)
  change uniformDistanceVariance S = 2*(∫ x in S, ‖x‖^2) - (pairDistance volume S S)^2 at s
  change uniformDistanceVariance T = 2*(∫ x in T, ‖x‖^2) - (pairDistance volume T T)^2 at t
  change uniformDistanceVariance T < uniformDistanceVariance S
  rw [s,t,hm]
  have nn (U : Set E) : 0 ≤ pairDistance volume U U :=
    integral_nonneg (fun _ => integral_nonneg (fun _ => dist_nonneg))
  exact sub_lt_sub_left ((sq_lt_sq₀ (nn _) (nn _)).mpr m) _

/-- Specialization to strict spherical concavity. -/
theorem matched_band_variance_strict [Nontrivial E] (S : Set E) (hS : MeasurableSet S)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hS1 : (volume : Measure E) S = 1) (hT1 : volume (radialBand (E := E) a b) = 1)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume) (h0 : ∫ x in S, x = 0)
    (hm : ∫ x in S, ‖x‖^2 = ∫ y in radialBand (E := E) a b, ‖y‖^2)
    (e : E) (he : ‖e‖ = 1)
    (hK : ∀ y : E, StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (hne : ¬ S =ᵐ[(volume : Measure E)] radialBand a b) :
    uniformDistanceVariance (radialBand (E := E) a b) < uniformDistanceVariance S :=
  matched_band_variance_strict_of_weak S hS a b ha hab hS1 hT1 h2 h0 hm e he
    (fun y => (hK y).concaveOn) hne

end DistanceVariance
#print axioms DistanceVariance.matched_band_variance_strict

#print axioms DistanceVariance.matched_band_variance_strict_of_weak
