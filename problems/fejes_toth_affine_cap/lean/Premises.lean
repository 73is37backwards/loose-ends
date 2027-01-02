module
public import problems.fejes_toth_affine_cap.lean.RadialArea
public import problems.fejes_toth_affine_cap.lean.PolarVolume
public import problems.fejes_toth_affine_cap.lean.Endpoint
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set

/-- The classical horizontal Schwarz reduction of a cap-cone pair to a right circular
cone, followed by a determinant-one normalization of its base radius.
Fejes Tóth, *Lagerungen*, Chapter V §12 final paragraph, explicitly gives the
rotational reduction. Standard supporting facts: horizontal Steiner symmetrizations
converge to Schwarz (Böröczky–Figalli–Ramos, Lemma 1.10.14); affine area does not
decrease (Theorem 8.C.2, Santaló; Ye §3.1), and is upper semicontinuous (Theorem 8.9.10).
Horizontal slices of the cone are homothetic copies of the original base, so the
Schwarz cone is right circular; containment and both separate volumes are preserved.
No bound on affine area is assumed here. -/
def PublishedSchwarzReduction (omega : Set Space → ℝ) : Prop :=
  ∀ c : CapPair, ∃ H : ℝ, ∃ f : ℝ → ℝ,
    0 < H ∧ Convex ℝ (radialBody f) ∧ baseEmbed baseDisk ⊆ radialBody f ∧
    radialBody f ⊆ cone baseDisk ((0 : Base), H) ∧
    geometricVolume (cone c.E c.apex) = geometricVolume (cone baseDisk ((0 : Base), H)) ∧
    geometricVolume c.body = geometricVolume (radialBody f) ∧
    omega c.body ≤ omega (radialBody f)

/-- Classical affine surface area on a convex graph: Trudinger–Wang, *The affine
Plateau problem*, (2.7)-(2.9), extended to nonsmooth convex functions using the
a.e. Hessian; equivalently Ye, arXiv:1205.6145v4, Lemma 2.1 with the classical exponent.
In polar coordinates the eigenvalues of the negative height Hessian are `g/r, g'`
for the radial slope `g`, and the flat base has zero Gaussian curvature.
The formula is not an extremal assertion. Nonnegativity is immediate from the
classical generalized curvature-area integral. -/
structure PublishedGraphArea (omega : Set Space → ℝ) : Prop where
  nonneg : ∀ c : CapPair, 0 ≤ omega c.body
  formula : ∀ H : ℝ, ∀ f : ℝ → ℝ, 0 < H → RadialHeight H f →
    omega (radialBody f) = radialCurvatureArea H f

lemma radial_volume_from_polar {H : ℝ} {f : ℝ → ℝ}
    (hH : 0 < H) (hf : RadialHeight H f) :
    geometricVolume (radialBody f) = capVolume (radialSlope H f) := by
  rw [geometricVolume_radialBody hf, capVolume, ← radial_height_volume_identity hH.le hf]
  ring

lemma radial_area_from_graph (omega : Set Space → ℝ) (P : PublishedGraphArea omega)
    {H : ℝ} {f : ℝ → ℝ} (hH : 0 < H) (hf : RadialHeight H f) :
    omega (radialBody f) = capArea (radialSlope H f) := by
  rw [P.formula H f hH hf, radial_area_identity]

lemma circular_cone_volume (H : ℝ) (hH : 0 < H) :
    geometricVolume (cone baseDisk ((0 : Base), H)) = coneVolume H := by
  rw [← fullConePair_body H hH]
  change geometricVolume (radialBody (linearHeight H)) = coneVolume H
  rw [radial_volume_from_polar hH (linearHeight_radial hH.le), capVolume, volumeIntegral_linear]
  unfold coneVolume
  ring

end FejesCap
