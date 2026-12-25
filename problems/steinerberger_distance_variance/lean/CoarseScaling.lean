module

public import problems.steinerberger_distance_variance.lean.SphereCoercivity
public import problems.steinerberger_distance_variance.lean.VolumeScaling
public import problems.steinerberger_distance_variance.lean.BallReduction

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped Pointwise
namespace DistanceVariance.BallReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The uniform-law mean-distance coarse bound at every positive finite volume. In
particular it can be used at unit *radius*, not just unit volume. -/
theorem normalized_coarse (S : Set E) (hS : MeasurableSet S) (hn : (volume:Measure E) S ≠ 0)
    (hf : volume S ≠ ⊤) (h2 : IntegrableOn (fun x:E=>‖x‖^2) S volume) (e:E) (he:‖e‖=1)
    (hK : ∀ y:E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    (avgD (cond volume S) (cond volume S))^2 ≤ (sphereChord e)^2*(∫ x:E, ‖x‖^2 ∂cond volume S) := by
  obtain ⟨r,hr,h1,_⟩:=exists_unit_rescaling S hn hf
  let T:=r • S
  let σ:=cond volume S; let τ:=cond volume T
  have hσ : IsProbabilityMeasure σ := ⟨by simp [σ,ProbabilityTheory.cond,ENNReal.inv_mul_cancel hn hf]⟩
  have τeq : τ = (volume:Measure E).restrict T := by simp [τ,T,ProbabilityTheory.cond,h1]
  have hτ : IsProbabilityMeasure τ := ⟨by simp [τeq,T,h1]⟩
  have hm := homothety_uniform r hr S
  have hme : MeasurableEmbedding (fun x:E => r • x) :=
    (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv.measurableEmbedding
  have hT : MeasurableSet T := hme.measurableSet_image.mpr hS
  have H := domain_mean_coarse T hT h1 (unit_rescaling_integrable hn h2 hr h1) e he hK
  have hpos : 0 ≤ pairDistance volume T T := integral_nonneg (fun _=>integral_nonneg (fun _=>dist_nonneg))
  have hmom : 0≤∫ x in T, ‖x‖^2 := integral_nonneg (fun _=>sq_nonneg _)
  have HH := (sq_le_sq₀ hpos (mul_nonneg (sphereChord_nonneg e) (Real.sqrt_nonneg _))).mpr H
  rw [mul_pow,Real.sq_sqrt hmom] at HH
  change (avgD ((volume:Measure E).restrict T) ((volume:Measure E).restrict T))^2 ≤ _ at HH
  rw [←τeq] at HH
  have hmom' : (∫ x:E, ‖x‖^2 ∂τ) = r^2*(∫ x:E, ‖x‖^2 ∂σ) := by
    have H := hm.integral_comp hme (fun x:E=>‖x‖^2)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,integral_const_mul] using H.symm
  have hD : avgD τ τ = r*avgD σ σ := by
    have H := hm.integral_comp hme (fun x:E=>∫ y:E,dist x y ∂τ)
    have G (x:E) := hm.integral_comp hme (fun y:E=>dist (r • x) y)
    have hrx (x:E) : (∫ y:E, dist (r • x) y ∂τ) = r * ∫ y:E, dist x y ∂σ := by
      simpa only [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr,integral_const_mul] using (G x).symm
    change (∫ x:E, ∫ y:E, dist (r • x) y ∂τ ∂σ) = avgD τ τ at H
    simp_rw [hrx] at H; rw [integral_const_mul] at H; exact H.symm
  rw [hmom',hD,mul_pow] at HH
  apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hr))
  nlinarith only [HH]

#print axioms normalized_coarse
end DistanceVariance.BallReduction
