module

public import problems.lassak_oriented_square.lean.Scaling

@[expose] public section

open Set
namespace LassakWidth

/-- The exact universal factor in Lassak's fixed-orientation square conjecture.
The width condition is the Euclidean directional width bound in every direction.
`FitsOriented K r c s` places a closed square of side `2*r` with first side
parallel to the prescribed unit vector `(c,s)` in `K`. -/
theorem lassak_square {K : Set Helly.Plane} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) {w : ℝ} (hwpos : 0 < w) (hw : Helly.WidthAtLeast K w)
    {c s : ℝ} (h : c^2+s^2=1) :
    Helly.FitsOriented K (w*(Real.sqrt (2-Real.sqrt 3)/2)) c s :=
  Helly.square_oriented_width hc hv hne hwpos hw h

/-- A compact convex equilateral triangle of exact width one attains the upper
bound for axis-parallel squares. Thus no universal factor can be larger. -/
theorem lassak_square_sharp :
    ∃ K : Set Helly.Plane, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
      (interior K).Nonempty ∧ Helly.WidthAtLeast K 1 ∧
      (∀ w : ℝ, Helly.WidthAtLeast K w → w ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r → Helly.Fits K r → 2*r ≤ Real.sqrt (2-Real.sqrt 3)) := by
  exact ⟨Sharp.K, Sharp.K_compact, Sharp.K_convex, Sharp.K_nonempty,
    Sharp.K_interior, Sharp.K_width_one, fun _ => Sharp.K_width_exact,
    Sharp.sharp_square_bound_literal⟩

end LassakWidth
