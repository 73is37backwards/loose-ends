module

public import problems.reduced_body_max_area.lean.Upper
public import problems.reduced_body_max_area.lean.Lower
public import problems.reduced_body_max_area.lean.Bridge

@[expose] public section

/-! # The largest area of planar reduced bodies -/

open Real Set MeasureTheory
open scoped ENNReal Pointwise

namespace ReducedBody

/-- **Upper bound**, strict, for every thickness. -/
theorem area_lt {R : Set Plane} (H : IsReduced R) :
    volume R < ENNReal.ofReal ((π + √3) / 6 * thickness R ^ 2) := by
  have hΔ := H.thickness_pos
  set c := (thickness R)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hΔ
  have H' := H.smul hc0
  have h1 : thickness (c • R) = 1 := by rw [thickness_smul hc0.le, hc, inv_mul_cancel₀ hΔ.ne']
  obtain ⟨h2, h3⟩ := H'.red h1
  have h4 := h2.area_lt H'.2.2.1 h3
  have e : R = thickness R • (c • R) := by rw [hc, smul_inv_smul₀ hΔ.ne']
  have h5 : volume R = ENNReal.ofReal (thickness R ^ 2) * volume (c • R) := by
    conv_lhs => rw [e]
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  rw [h5, mul_comm ((π + √3) / 6), ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.mul_lt_mul_right (by simpa using hΔ.ne') ENNReal.ofReal_ne_top h4

/-- **The largest area of planar reduced bodies.** The area of a planar reduced body of thickness
`Δ` is less than `(π + √3) / 6 * Δ ^ 2`, and the constant cannot be improved. -/
theorem reduced_body_max_area :
    (∀ R : Set Plane, IsReduced R → volume R < ENNReal.ofReal ((π + √3) / 6 * thickness R ^ 2)) ∧
    ∀ c < (π + √3) / 6, ∃ R : Set Plane, IsReduced R ∧ thickness R = 1 ∧
      ENNReal.ofReal c < volume R := by
  refine ⟨fun R H => area_lt H, fun c hc => ?_⟩
  obtain ⟨K, h1, h2, h3⟩ := exists_reduced (ε := ((π + √3) / 6 - max c 0) / 2) (by
    have : max c 0 < (π + √3) / 6 := max_lt hc (by positivity)
    linarith)
  have hm : max c 0 < (π + √3) / 6 := max_lt hc (by positivity)
  refine ⟨K, h1, h2, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left c 0)) (lt_of_lt_of_le ?_ h3)⟩
  have := le_max_right c 0
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end ReducedBody
