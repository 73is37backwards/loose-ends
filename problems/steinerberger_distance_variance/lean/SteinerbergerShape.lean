module

public import problems.steinerberger_distance_variance.lean.LebesgueCompletion
public import problems.steinerberger_distance_variance.lean.DimensionKernel

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric DistanceVariance.AnnulusMoments

/-- At every prescribed positive volume in each finite dimension d ≥ 5, a minimizer
exists among all Lebesgue-measurable sets, and *every* minimizer agrees a.e., after
translation, with a spherical annulus of positive inner radius. No convex set agrees
with it a.e. Radius bounds here are squared radii.

Exactly one literature result remains an input: Lavault's small-cavity strict comparison
against the closed unit ball, stated in the paper's radius-one, equal-volume normalization.
The geometric projection for spherical concavity, negative-type rigidity, coercivity,
attainment, scaling, and passage to the Lebesgue completion are all proved. -/
theorem steinerberger_annulus (d : ℕ) (hd : 5 ≤ d) (v : ℝ) (hv : 0 < v)
    (lavault_small_cavity : ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=EuclideanSpace ℝ (Fin d)) r ((1+r^d)^((d:ℝ)⁻¹))) <
      normalizedDistanceVariance (closedBall (0:EuclideanSpace ℝ (Fin d)) 1)) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), volume S = ENNReal.ofReal v ∧ IsLebesgueMinimizer S) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsLebesgueMinimizer S →
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S := by
  let : NeZero d := ⟨by omega⟩
  apply shape_classification_completion v
  apply high_dimensional_shape_of_weak d hd v hv (spherical_concavity_all d (by omega))
  apply cavity_of_unit_ball
  simpa [DistanceVariance.AnnulusMoments.dimension,DistanceVariance.AnnulusMoments.radius] using lavault_small_cavity

end DistanceVariance
#print axioms DistanceVariance.steinerberger_annulus
