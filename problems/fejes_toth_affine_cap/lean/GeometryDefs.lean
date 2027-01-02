module
public import problems.fejes_toth_affine_cap.lean.Defs
@[expose] public section

noncomputable section

namespace FejesCap
open MeasureTheory Set

abbrev Base := EuclideanSpace ℝ (Fin 2)
abbrev Space := Base × ℝ

def baseDisk : Set Base := Metric.closedBall 0 1

def baseEmbed (E : Set Base) : Set Space := (fun x : Base => (x, (0 : ℝ))) '' E

def cone (E : Set Base) (p : Space) : Set Space := convexHull ℝ (baseEmbed E ∪ {p})

def radialBody (f : ℝ → ℝ) : Set Space :=
  {p : Space | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ f ‖p.1‖}

def geometricVolume (B : Set Space) : ℝ := (volume B).toReal

/-- The source's cone and convex cap, after a rigid motion placing the base in `z=0`.
The apex need not be above the center, and the base need not be a disk in the circular sense. -/
structure CapPair where
  E : Set Base
  apex : Space
  body : Set Space
  E_convex : Convex ℝ E
  E_compact : IsCompact E
  E_interior : (interior E).Nonempty
  apex_pos : 0 < apex.2
  body_convex : Convex ℝ body
  body_compact : IsCompact body
  body_interior : (interior body).Nonempty
  base_in_body : baseEmbed E ⊆ body
  body_in_cone : body ⊆ cone E apex

/-- Ordinary radial heights of convex caps in a right circular unit-base cone. -/
structure RadialHeight (H : ℝ) (f : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) f
  antitone : AntitoneOn f (Icc 0 1)
  nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ f r
  le_cone : ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ H * (1 - r)

end FejesCap
