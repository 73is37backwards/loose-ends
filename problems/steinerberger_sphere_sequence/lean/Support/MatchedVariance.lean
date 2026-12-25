module

public import problems.steinerberger_sphere_sequence.lean.Support.ShellKernel
public import problems.steinerberger_sphere_sequence.lean.Support.DistanceMoments

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The probability variance of the Euclidean separation of two independent
uniform points in a set of unit Lebesgue volume. -/
def uniformDistanceVariance (S : Set E) : ℝ :=
  variance (fun w : E × E => dist w.1 w.2)
    (((volume : Measure E).restrict S).prod ((volume : Measure E).restrict S))

/-- The area/volume is normalized to one, so the two restricted Haar measures
in the conclusion are already normalized uniform probability laws.

The only analytic hypothesis, hK, is the spherical-kernel concavity from
Frank–Matzke, Cor. 6 and proof of Prop. 11, valid for dimension at least 3.
It is an explicit premise, not an axiom. Matching existence and uniqueness,
classification of the minimizing radius and strictness are NOT this theorem. -/
theorem matched_band_variance (S : Set E) (hS : MeasurableSet S)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hS1 : (volume : Measure E) S = 1) (hT1 : volume (radialBand (E := E) a b) = 1)
    (h2 : IntegrableOn (fun x : E => ‖x‖^2) S volume) (h0 : ∫ x in S, x = 0)
    (hm : ∫ x in S, ‖x‖^2 = ∫ y in radialBand (E := E) a b, ‖y‖^2)
    (e : E) (he : ‖e‖ = 1)
    (hK : ∀ y : E, ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    uniformDistanceVariance (radialBand (E := E) a b) ≤ uniformDistanceVariance S := by
  let T := radialBand (E := E) a b
  let F : ℝ → ℝ := fun t => shellPot a b (Real.sqrt t • e)
  have hc : ConcaveOn ℝ (Ici 0) F := shellPot_concave_of_kernel a b hT1 e he hK
  have hp (x : E) : F (‖x‖^2) = ∫ y in T, dist x y := by
    change shellPot a b (Real.sqrt (‖x‖^2) • e) = shellPot a b x
    apply shellPot_radial
    simp [norm_smul,he,Real.sqrt_sq (norm_nonneg x)]
  have m := euclidean_band_mean_distance volume S T ha hab rfl hS (band_meas a b) hS1 hT1 h2
    (band2 a b hT1) hm F hc hp e he
  have : IsProbabilityMeasure ((volume : Measure E).restrict S) := ⟨by simpa using hS1⟩
  have : IsProbabilityMeasure ((volume : Measure E).restrict T) := ⟨by simpa [T] using hT1⟩
  have s := centered_pair_variance ((volume : Measure E).restrict S) h2 h0
  have t := centered_pair_variance ((volume : Measure E).restrict T) (band2 a b hT1) (band_center a b)
  change uniformDistanceVariance S = 2*(∫ x in S, ‖x‖^2) - (pairDistance volume S S)^2 at s
  change uniformDistanceVariance T = 2*(∫ x in T, ‖x‖^2) - (pairDistance volume T T)^2 at t
  change uniformDistanceVariance T ≤ uniformDistanceVariance S
  rw [s,t,hm]
  have nn (U : Set E) : 0 ≤ pairDistance volume U U :=
    integral_nonneg (fun _ => integral_nonneg (fun _ => dist_nonneg))
  exact sub_le_sub_left ((sq_le_sq₀ (nn _) (nn _)).mpr m) _

end DistanceVariance
#print axioms DistanceVariance.matched_band_variance
