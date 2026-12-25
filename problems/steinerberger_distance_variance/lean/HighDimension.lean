module

public import problems.steinerberger_distance_variance.lean.ExtendedCost
public import problems.steinerberger_distance_variance.lean.SphereCoercivity

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory

/-- Every minimizer at any positive prescribed volume, allowing all measurable sets,
is a translated nonconvex genuine annulus in dimension five or higher. Exactly two input
propositions remain external here: ordinary spherical concavity (Frank--Matzke, Cor. 6 /
proof of Prop. 11), and a strictly better annular competitor (Lavault, Thm. 2(5)).
In particular no strict spherical concavity, strong negative type, attained minimizing
radius, domain regularity, barycenter, finite moment, or uniqueness of the radius is assumed. -/
theorem high_dimensional_shape_of_weak (d : ℕ) (hd : 5 ≤ d) (v : ℝ) (hv : 0 < v)
    (frank_matzke_concavity : ∀ y : EuclideanSpace ℝ (Fin d),
      ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (lavault_small_cavity : ∃ u : ℝ, 0 < u ∧
      uniformDistanceVariance (unitAnnulus (E:=EuclideanSpace ℝ (Fin d)) u) <
      uniformDistanceVariance (unitAnnulus (E:=EuclideanSpace ℝ (Fin d)) 0)) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), volume S = ENNReal.ofReal v ∧ IsExtendedMinimizer S) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsExtendedMinimizer S →
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S := by
  let : NeZero d := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  exact geometric_variance_classification_of_weak v hv frank_matzke_concavity
    (shell_variance_coercive e he frank_matzke_concavity) lavault_small_cavity

/-- Sharp global shape for all Lebesgue measurable competitors, at arbitrary
prescribed real volume, in each dimension at least five.

ONLY TWO explicitly named inputs are not proved here:
* the actual Euclidean spherical distance kernel is strictly concave in the
  squared radius (deducible from Frank--Matzke, Cor. 6 + its hypergeometric
  formula; also independently proved in the manuscript);
* a genuine annular competitor improves upon the ball (Lavault Thm. 2(5)).

They are theorem arguments, not axioms. The conclusion uses the extended real
variance and so includes infinite-second-moment competitors. No barycenter,
radiality, regular boundary, existence or compactness hypothesis is imposed. -/
theorem high_dimensional_shape (d : ℕ) (hd : 5 ≤ d) (v : ℝ) (hv : 0 < v)
    (spherical_strict_concavity : ∀ y : EuclideanSpace ℝ (Fin d),
      StrictConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y))
    (lavault_small_cavity : ∃ u : ℝ, 0 < u ∧
      uniformDistanceVariance (unitAnnulus (E:=EuclideanSpace ℝ (Fin d)) u) <
      uniformDistanceVariance (unitAnnulus (E:=EuclideanSpace ℝ (Fin d)) 0)) :
    (∃ S : Set (EuclideanSpace ℝ (Fin d)), volume S = ENNReal.ofReal v ∧ IsExtendedMinimizer S) ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsExtendedMinimizer S →
      ∃ z : EuclideanSpace ℝ (Fin d), ∃ a b : ℝ, 0 < a ∧ a < b ∧
        (translateDomain S z =ᵐ[volume] radialBand a b) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → ¬ K =ᵐ[volume] S :=
  high_dimensional_shape_of_weak d hd v hv (fun y => (spherical_strict_concavity y).concaveOn) lavault_small_cavity

end DistanceVariance
#print axioms DistanceVariance.high_dimensional_shape

#print axioms DistanceVariance.high_dimensional_shape_of_weak
