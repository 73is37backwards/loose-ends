module

public import problems.fejes_toth_affine_cap.lean.GeometryDefs

@[expose] public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace FejesCap

/-- The actual geometric cone is bounded, so its Lebesgue volume is finite. -/
theorem cone_measure_lt_top (c : CapPair) :
    (volume : Measure Space) (cone c.E c.apex) < ∞ := by
  have he : IsCompact (baseEmbed c.E) := c.E_compact.image
    (continuous_id.prodMk continuous_const)
  have hc : IsCompact (baseEmbed c.E ∪ {c.apex}) := he.union isCompact_singleton
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0:Space)).mp hc.isBounded
  have hK : cone c.E c.apex ⊆ closedBall 0 R := convexHull_min hR (convex_closedBall 0 R)
  exact lt_of_le_of_lt (measure_mono hK) measure_closedBall_lt_top

/-- Nonempty interior excludes zero cap volume, and containment excludes cap
volume greater than cone volume. No analytic or symmetrization premise is needed. -/
theorem capPair_volume_bounds (c : CapPair) :
    0 < geometricVolume c.body ∧ geometricVolume c.body ≤ geometricVolume (cone c.E c.apex) := by
  have hp : 0 < (volume : Measure Space) c.body :=
    (isOpen_interior.measure_pos volume c.body_interior).trans_le (measure_mono interior_subset)
  unfold geometricVolume
  exact ⟨ENNReal.toReal_pos hp.ne' c.body_compact.measure_lt_top.ne,
    ENNReal.toReal_mono (cone_measure_lt_top c).ne (measure_mono c.body_in_cone)⟩

end FejesCap
