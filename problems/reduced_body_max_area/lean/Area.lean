module

public import problems.reduced_body_max_area.lean.Cut

@[expose] public section

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

/-- The triangle with vertices `0`, `p`, `q`. -/
def tri (p q : Plane) : Set Plane := {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ z = a • p + b • q}

/-- Twice the signed area. -/
def cross (p q : Plane) : ℝ := p 0 * q 1 - p 1 * q 0

theorem volume_std_triangle_prod :
    volume {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} ≤ ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := by
    measurability
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have h1 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}) ≤
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} ⊆ Icc 0 (1 - x) := by
        rintro y ⟨-, h2, h3⟩; simp only at h2 h3; exact ⟨h2, by linarith⟩
      refine (measure_mono this).trans ?_
      rw [Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx, nonpos_iff_eq_zero]
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} = ∅ := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [this, measure_empty]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp; norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.zero_apply]; linarith [hx.2]

/-- Coordinates of the plane, as a measurable equivalence with `ℝ × ℝ`. -/
theorem volume_std_triangle :
    volume {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} ≤ ENNReal.ofReal (1 / 2) := by
  have h1 := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  refine le_trans (le_of_eq ?_) volume_std_triangle_prod
  rw [← h1.measure_preimage]
  · rfl
  · apply MeasurableSet.nullMeasurableSet
    measurability

/-- The linear map with columns `p` and `q`. -/
def colMap (p q : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z 0 • p + z 1 • q
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

theorem det_colMap (p q : Plane) : LinearMap.det (colMap p q) = cross p q := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, colMap, cross]; ring

theorem volume_tri_le (p q : Plane) : volume (tri p q) ≤ ENNReal.ofReal (|cross p q| / 2) := by
  have h1 : tri p q = colMap p q '' {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := by
    ext z
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨!₂[a, b], by simp [ha, hb, hab], by simp [colMap]⟩
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨w 0, w 1, h1, h2, h3, rfl⟩
  rw [h1, Measure.addHaar_image_linearMap, det_colMap]
  calc ENNReal.ofReal |cross p q| * _ ≤ ENNReal.ofReal |cross p q| * ENNReal.ofReal (1 / 2) := by
        gcongr; exact volume_std_triangle
    _ = _ := by rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1; ring

end ReducedBody
