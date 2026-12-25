module

public import problems.steinerberger_sphere_sequence.lean.Support.MatchedVariance

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]

/-- A translate by the additive vector c (the minus sign for centering is
inserted by `centeredDomain`). -/
def translateDomain (S : Set E) (c : E) : Set E := (fun x : E => x+c) '' S

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma translate_emb (c : E) : MeasurableEmbedding (fun x : E => x+c) :=
  (MeasurableEquiv.addRight c).measurableEmbedding

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem translate_meas {S : Set E} (hS : MeasurableSet S) (c : E) :
    MeasurableSet (translateDomain S c) := (translate_emb c).measurableSet_image' hS

theorem translate_volume (S : Set E) (c : E) : volume (translateDomain S c) = volume S := by
  let f : E → E := fun x => x+c
  have hpre : f ⁻¹' (f '' S) = S := (translate_emb c).injective.preimage_image S
  have h := measure_preimage_add_right (volume : Measure E) c (f '' S)
  change volume (f ⁻¹' (f '' S)) = volume (f '' S) at h
  rw [hpre] at h; exact h.symm

private lemma translate_mp (S : Set E) (c : E) :
    MeasurePreserving (fun x:E => x+c) (volume.restrict S) (volume.restrict (translateDomain S c)) :=
  (measurePreserving_add_right (volume : Measure E) c).restrict_image_emb (translate_emb c) S

theorem translate_preserves_variance (S : Set E) (c : E) :
    uniformDistanceVariance (translateDomain S c) = uniformDistanceVariance S := by
  have hp := translate_mp S c
  have H := (hp.prod hp).variance_fun_comp
    (f := fun w : E × E => dist w.1 w.2) (by fun_prop)
  change _ = uniformDistanceVariance (translateDomain S c) at H
  rw [← H]
  apply congrArg (fun f => variance f ((volume.restrict S).prod (volume.restrict S)))
  funext w
  exact dist_add_right _ _ _

def centeredDomain (S : Set E) : Set E := translateDomain S (-(∫ x in S, x))

/-- Every unit-volume finite-second-moment domain is variance-equivalent to a
measurable centered unit-volume domain, via its explicit barycentric translate. -/
theorem center_domain (S : Set E) (hs : MeasurableSet S) (hm : volume S = 1)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume) :
    MeasurableSet (centeredDomain S) ∧ volume (centeredDomain S) = 1 ∧
    IntegrableOn (fun x : E => ‖x‖^2) (centeredDomain S) volume ∧
    (∫ x in centeredDomain S, x) = 0 ∧
    uniformDistanceVariance (centeredDomain S) = uniformDistanceVariance S := by
  let c : E := -(∫ x in S, x)
  let ρ := (volume : Measure E).restrict S
  have : IsProbabilityMeasure ρ := ⟨by simpa [ρ] using hm⟩
  have hL : MemLp (fun x : E => x) 2 ρ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr h2
  have hL' : MemLp (fun x : E => x+c) 2 ρ := hL.add (memLp_const c)
  have h2' : Integrable (fun x : E => ‖x+c‖^2) ρ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp hL'
  have hp := translate_mp S c
  refine ⟨translate_meas hs c,(translate_volume S c).trans hm,?_,?_,translate_preserves_variance S c⟩
  · exact (hp.integrable_comp_emb (translate_emb c) (g := fun x => ‖x‖^2)).mp h2'
  · have H := hp.integral_comp (translate_emb c) (fun x : E => x)
    change (∫ x, x+c ∂ρ) = ∫ x in centeredDomain S, x at H
    rw [← H,integral_add (hL.integrable (by norm_num)) (integrable_const c)]
    simp [c,ρ]

end DistanceVariance
#print axioms DistanceVariance.center_domain
