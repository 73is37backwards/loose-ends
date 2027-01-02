module
public import problems.melzak_right_cylinder.lean.Defs
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise
noncomputable section

/-- Elementary Euclidean measure and convexity facts used in the lower proof.
These are generic facts about bodies, projections, slices and segment addition. -/
structure LowerFacts (n : ℕ) : Prop where
  vol_pos : ∀ K : Set (E n), Body K → 0 < vol K
  inball : ∀ K : Set (E n), Body K → CenteredSecondMoment K 1 →
    Metric.closedBall 0 1 ⊆ K
  projection_pos : ∀ (K : Set (E n)) (u : E n), Body K → ‖u‖=1 →
    0 < projectionArea K u
  seg_body : ∀ (Q : Set (E n)) (u : E n) (t : ℝ), Body Q → ‖u‖=1 → 0≤t →
    Body (Q + segment u (-t) t)
  seg_vol : ∀ (Q : Set (E n)) (u : E n) (t : ℝ), Body Q → ‖u‖=1 → 0≤t →
    vol (Q + segment u (-t) t) = vol Q + 2*t*projectionArea Q u
  proj_mono : ∀ (Q K : Set (E n)) (u : E n), Body Q → Body K → K⊆Q →
    projectionArea K u ≤ projectionArea Q u
  vol_mono_compact : ∀ A B : Set (E n), IsCompact A → IsCompact B → A⊆B → vol A≤vol B
  homothety_compact : ∀ (K : Set (E n)) (c : E n) (r : ℝ), IsCompact K →
    IsCompact (homothety K c r)
  homothety_vol : ∀ (K : Set (E n)) (r : ℝ), IsCompact K → 0≤r →
    vol (homothety K 0 r) = r^n*vol K
  erosion_vol : ∀ (K : Set (E n)) (u : E n) (l : ℝ), Body K → ‖u‖=1 → 0≤l →
    vol K-l*projectionArea K u ≤ vol (erode K u l)
  slab_erosion_mass : ∀ (K : Set (E n)) (u : E n) (l : ℝ), Body K →
    CenteredSecondMoment K 1 → ‖u‖=1 → 0≤l →
    vol (erode K u l)-vol K/4 ≤ vol (erode K u l ∩ slab u (-2) 2)
  slice_average : ∀ (Q : Set (E n)) (u : E n) (a b : ℝ), IsCompact Q →
    ‖u‖=1 → a<b →
    ∃ s ∈ Icc a b, vol (Q ∩ slab u a b) ≤ (b-a)*area Q u s
  tube_volume : ∀ (Q : Set (E n)) (u : E n) (s l : ℝ), IsCompact Q →
    ‖u‖=1 → 0≤l →
    vol (tube {x | x∈Q ∧ inner ℝ u x=s} u l) = l*area Q u s

end
end MelzakCylinder
