module
public import problems.alesker_zonoid_moments.lean.PlanarRadial
public import problems.alesker_zonoid_moments.lean.IntervalGeometry
public import problems.alesker_zonoid_moments.lean.NegativeAssembly
public import problems.alesker_zonoid_moments.lean.ExtrusionFibers
public import problems.alesker_zonoid_moments.lean.StretchGeometry
public import problems.alesker_zonoid_moments.lean.OrthogonalGeometry
public import problems.alesker_zonoid_moments.lean.GeneralQuadratic
@[expose] public section
namespace AleskerMoment

noncomputable section

/-- Longitudinal extrusion identity, discharged by compact convex interval fibres. -/
theorem extrusion_fubini : ExtrusionFubiniInput := by
  intro m q U x _ _
  exact extrusion_fubini_geometry m q U x

/-- Longitudinal change of variables, discharged by Lebesgue measure scaling. -/
theorem stretch_changeOfVariables : StretchChangeOfVariablesInput := by
  intro m q U M x hM hx
  exact stretch_change_geometry m q U M x hM hx

/-- Orthogonal product identity, discharged by the product measure formula. -/
theorem orthogonal_fubini : OrthogonalFubiniInput := by
  intro d m q U s x hs hx
  exact orthogonal_fubini_geometry d m q U s x hs hx

/-- For every dimension at least three and every even moment of degree at
least four there is a family of actual centered segments with a strictly
negative coefficient. Only the two stated published geometric inputs
are used; all propagation identities are proved in this development. -/
theorem zonoid_moment_segment_counterexample
    (hPoly : PublishedMomentPolynomiality) (hLP : PublishedLPTileFormula)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    SegmentMomentNegative d (radialWeight q) :=
  all_negative_segment_families hPoly hLP extrusion_fubini
    stretch_changeOfVariables orthogonal_fubini hd hq

/-- Sharp universal classification within origin-symmetric zonoids, not
a characterization of individual families of arbitrary symmetric convex bodies.
The five explicit published inputs are polynomiality, continuity, generic
LP tiling, classical mixed-volume positivity, and Mao–Liu's quadratic theorem. -/
theorem zonoid_moment_classification
    (hPoly : PublishedMomentPolynomiality) (hCont : PublishedMomentContinuity)
    (hLP : PublishedLPTileFormula) (hZero : PublishedMixedVolumePositivity)
    (hOne : PublishedQuadraticPositivity)
    {d q : ℕ} (hd : 1 ≤ d) :
    UniversalPositive d q ↔ d ≤ 2 ∨ q ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    have hd' : 3 ≤ d := by omega
    have hq' : 2 ≤ q := by omega
    exact universal_not_positive hPoly hLP extrusion_fubini stretch_changeOfVariables
      orthogonal_fubini hd' hq' h
  · rintro (hdl | hql)
    · have hcases : d = 1 ∨ d = 2 := by omega
      rcases hcases with rfl | rfl
      · exact one_dim_universal_positive hCont q
      · exact planar_universal_positive hLP hPoly hCont q
    · have hcases : q = 0 ∨ q = 1 := by omega
      rcases hcases with rfl | rfl
      · exact hZero d
      · exact hOne d

end

#print axioms zonoid_moment_segment_counterexample
#print axioms zonoid_moment_classification

end AleskerMoment
