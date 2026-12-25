module

public import problems.steinerberger_sphere_sequence.lean.SphereCellsCore
public import problems.steinerberger_sphere_sequence.lean.CubeArea
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence.SphereCells
open Set MeasureTheory Metric
open scoped ENNReal NNReal BigOperators
open GridCells

theorem chart_area (j : Fin 6) (B : Set P) (hB : MeasurableSet B)
    (hBs : B ⊆ CubeCharts.square) :
    sigma (sphereChart j '' B) = (6:ℝ≥0∞)⁻¹ * volume B := by
  have hm := CubeCharts.baseChart_image_meas B hB hBs
  have hmeas := CubeCharts.chart_image_meas j B hm
  have he : sphereChart j '' B = Subtype.val ⁻¹' (CubeCharts.chart j '' B) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,h⟩
      exact ⟨p,hp,Subtype.ext h⟩
  have H := CubeCharts.chart_image_measure j B hm
  rw [CubeCharts.baseChart_area' B hB hBs] at H
  rw [ConeChart.sigma,Measure.map_apply measurable_subtype_coe hmeas] at H
  simpa only [he,sigma] using H

theorem imageCell_measurable (n : ℕ) (i : SphereCellIdx n) :
    MeasurableSet (imageCell n i) := by
  rw [imageCell_preimage]
  apply (CubeCharts.chart_image_meas _ _ _).preimage measurable_subtype_coe
  exact CubeCharts.baseChart_image_meas _ (cell_measurable n i.2)
    ((cell_subset_closed n i.2).trans (closedCell_subset_square n i.2))

theorem imageCell_mass (n : ℕ) (i : SphereCellIdx n) :
    sigma (imageCell n i) = ENNReal.ofReal ((mesh n)^2/6) := by
  rw [imageCell,chart_area _ _ (cell_measurable n i.2)
    ((cell_subset_closed n i.2).trans (closedCell_subset_square n i.2)),cell_volume]
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<6)]
  norm_num [mul_comm]

theorem imageCell_real_mass (n : ℕ) (i : SphereCellIdx n) :
    sigma.real (imageCell n i) = (mesh n)^2/6 := by
  rw [measureReal_def,imageCell_mass,ENNReal.toReal_ofReal (by positivity)]

theorem sigma_partition (n : ℕ) (hn : 0<n) :
    ∑ i : SphereCellIdx n, sigma.restrict (imageCell n i) = sigma := by
  have hm : MeasurableSet (⋃ i : SphereCellIdx n, imageCell n i) :=
    MeasurableSet.iUnion (imageCell_measurable n)
  have hmass : sigma (⋃ i : SphereCellIdx n, imageCell n i) = 1 := by
    have H : sigma.real (⋃ i : SphereCellIdx n, imageCell n i) = 1 := by
      have he : (⋃ i : SphereCellIdx n, imageCell n i) =
          ⋃ i ∈ (Finset.univ : Finset (SphereCellIdx n)), imageCell n i := by simp
      rw [he,measureReal_biUnion_finset (μ:=sigma)
        (fun i _ j _ hne ↦ imageCells_disjoint n hne) (fun i _ ↦ imageCell_measurable n i)
        (fun i _ ↦ measure_ne_top sigma (imageCell n i))]
      simp only [imageCell_real_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [sphereCell_card n hn]
      field_simp [show mesh n ≠ 0 from (mesh_pos hn).ne']
    rw [← ofReal_measureReal (μ:=sigma) (s:=⋃ i : SphereCellIdx n, imageCell n i),H,ENNReal.ofReal_one]
  have hae : (⋃ i : SphereCellIdx n, imageCell n i) =ᵐ[sigma] univ :=
    (ae_eq_univ_iff_measure_eq hm.nullMeasurableSet).mpr (by simpa using hmass)
  have H := Measure.restrict_iUnion (μ:=sigma) (imageCells_disjoint n) (imageCell_measurable n)
  rw [Measure.restrict_congr_set hae,Measure.restrict_univ,Measure.sum_fintype] at H
  exact H.symm

/-- Raw restricted planar volume is carried to the appropriate surface
measure restricted to the image cell, with the exact factor one-sixth. -/
theorem chart_restrict (n : ℕ) (i : SphereCellIdx n) :
    sigma.restrict (imageCell n i) =
      (6:ℝ≥0∞)⁻¹ • (Measure.map (sphereChart i.1) (volume.restrict (cell n i.2))) := by
  ext s hs
  rw [Measure.restrict_apply hs,smul_apply,smul_eq_mul,
    Measure.map_apply (sphereChart_measurable i.1) hs,
    Measure.restrict_apply (hs.preimage (sphereChart_measurable i.1))]
  let B := sphereChart i.1 ⁻¹' s ∩ cell n i.2
  have hm : MeasurableSet B := (hs.preimage (sphereChart_measurable i.1)).inter (cell_measurable n i.2)
  have hBs : B⊆CubeCharts.square := inter_subset_right.trans
    ((cell_subset_closed n i.2).trans (closedCell_subset_square n i.2))
  have he : s ∩ imageCell n i = sphereChart i.1 '' B := by
    ext x
    constructor
    · rintro ⟨hx,⟨p,hp,rfl⟩⟩
      exact ⟨p,⟨hx,hp⟩,rfl⟩
    · rintro ⟨p,⟨hp,hq⟩,rfl⟩
      exact ⟨hp,mem_image_of_mem _ hq⟩
  rw [he,chart_area _ B hm hBs]

/-- Uniform probability on an open parameter cell. Its boundary has zero
volume, so this is also the normalized uniform law of the closed cell. -/
def uniformCell (n : ℕ) (i : CellIdx n) : Measure P :=
  (volume (cell n i))⁻¹ • volume.restrict (cell n i)

def weight (n : ℕ) : ℝ≥0 := ⟨(mesh n)^2/6,by positivity⟩

lemma uniformCell_prob (n : ℕ) (i : CellIdx n) :
    IsProbabilityMeasure (uniformCell n i) := by
  have hp : 0 < mesh n := mesh_pos (Fin.pos i.1)
  have h0 : volume (cell n i) ≠ 0 := by rw [cell_volume]; exact (show 0 < ENNReal.ofReal ((mesh n)^2) by positivity).ne'
  have hf : volume (cell n i) ≠ ∞ := by rw [cell_volume]; exact ENNReal.ofReal_ne_top
  unfold uniformCell
  rw [isProbabilityMeasure_iff,smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,ENNReal.inv_mul_cancel h0 hf]

instance uniformCell_probability (n : ℕ) (i : CellIdx n) : IsProbabilityMeasure (uniformCell n i) :=
  uniformCell_prob n i

theorem weighted_uniform_restrict (n : ℕ) (i : SphereCellIdx n) :
    weight n • Measure.map (sphereChart i.1) (uniformCell n i.2) = sigma.restrict (imageCell n i) := by
  rw [chart_restrict,uniformCell,Measure.map_smul _ (sphereChart_measurable i.1).aemeasurable]
  change (weight n : ℝ≥0∞) • (volume (cell n i.2))⁻¹ • (Measure.map (sphereChart i.1) (volume.restrict (cell n i.2))) = _
  rw [smul_smul]
  congr 1
  change (weight n : ℝ≥0∞) * (volume (cell n i.2))⁻¹ = (6:ℝ≥0∞)⁻¹
  rw [cell_volume]
  have hp : 0 < mesh n := mesh_pos (Fin.pos i.2.1)
  have hw : (weight n : ℝ≥0∞)=ENNReal.ofReal ((mesh n)^2/6) := by
    rw [ENNReal.ofReal_eq_coe_nnreal]; rfl
  rw [hw,div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<6)]
  simp only [ENNReal.ofReal_ofNat]
  rw [mul_comm (ENNReal.ofReal _) _,mul_assoc,ENNReal.mul_inv_cancel
    ((show 0 < ENNReal.ofReal ((mesh n)^2) by positivity).ne') ENNReal.ofReal_ne_top,mul_one]

theorem uniform_mixture (n : ℕ) (hn : 0<n) :
    ∑ i : SphereCellIdx n, weight n • Measure.map (sphereChart i.1) (uniformCell n i.2) = sigma := by
  simp_rw [weighted_uniform_restrict]
  exact sigma_partition n hn

/-- The actual cell geometry fed into the general all-power interaction
estimate; its cap count is computed using the normalized sphere measure. -/
theorem actual_block_bound (n : ℕ) (hn : 0<n) (E : SphereCellIdx n → SphereCellIdx n → ℝ)
    {K R0 C α : ℝ} (hK:0≤K) (hR0:0<R0) (hC:0≤C) (hα:0<α) (hα2:α<2)
    (hLip : ∀ (j:Fin 6) p q, p∈CubeCharts.square → q∈CubeCharts.square →
      ‖CubeCharts.chart j p-CubeCharts.chart j q‖≤K*‖p-q‖)
    (hnear : ∀ i j, dist (center n i) (center n j) ≤ R0*mesh n → |E i j| ≤ C*(mesh n)^(4+α))
    (hfar : ∀ i j, R0*mesh n < dist (center n i) (center n j) →
      |E i j| ≤ C*(mesh n)^8*(dist (center n i) (center n j))^(α-4)) :
    ∑ i,∑ j, |E i j| ≤ BlockCount.boundConstant K R0 C α*(mesh n)^(2+α) := by
  exact BlockCount.block_interaction_bound sigma (center n) (imageCell n) E
    (mesh_pos hn) hK hR0 hC hα hα2 (imageCell_measurable n)
    (fun i j hne ↦ (imageCells_disjoint n hne).aedisjoint) (imageCell_real_mass n)
    (fun i ↦ imageCell_contain n i hK hLip) (fun i r hr ↦ sigma_cap _ _ hr)
    (sphereCell_card n hn).le hnear hfar

#print axioms chart_area
#print axioms sigma_partition
#print axioms chart_restrict
#print axioms uniform_mixture
#print axioms actual_block_bound
end SphereSequence.SphereCells
