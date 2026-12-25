module

public import problems.steinerberger_sphere_sequence.lean.GridCells
public import problems.steinerberger_sphere_sequence.lean.CubeCDF
public import problems.steinerberger_sphere_sequence.lean.ConeChart
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence.CubeCharts
open Set MeasureTheory Metric WithLp
open scoped ENNReal

def flipZero : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 3 ↦
    if i = 0 then LinearIsometryEquiv.neg ℝ (E:=ℝ) else LinearIsometryEquiv.refl ℝ ℝ)

def swap01 : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0:Fin 3) 1)

def swap12 : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1:Fin 3) 2)

def chartIso (j : Fin 6) : E ≃ₗᵢ[ℝ] E :=
  if j=0 then LinearIsometryEquiv.refl ℝ E
  else if j=1 then flipZero
  else if j=2 then swap01
  else if j=3 then flipZero.trans swap01
  else if j=4 then swap01.trans swap12
  else (flipZero.trans swap01).trans swap12

lemma flipZero_apply (x : E) (i : Fin 3) :
    flipZero x i = if i=0 then -(x i) else x i := by
  rw [flipZero,LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases H : i=0 <;> simp [H]

lemma swap01_apply (x : E) (i : Fin 3) :
    swap01 x i = x (Equiv.swap (0:Fin 3) 1 i) := by
  simp [swap01,Equiv.piCongrLeft'_apply]

lemma swap12_apply (x : E) (i : Fin 3) :
    swap12 x i = x (Equiv.swap (1:Fin 3) 2 i) := by
  simp [swap12,Equiv.piCongrLeft'_apply]

theorem chartIso_apply (j : Fin 6) (p : P) :
    chartIso j (baseChart p) = chart j p := by
  apply PiLp.ext
  intro i
  fin_cases j <;> fin_cases i <;>
    simp [chartIso,chart,baseChart,flipZero_apply,swap01_apply,swap12_apply,
      Equiv.swap_apply_def,Matrix.cons_val_zero,LinearIsometryEquiv.trans_apply]

theorem baseChart_inj : InjOn baseChart square := by
  intro p hp q hq h
  apply uv_inj hp hq
  have H := congrArg ConeChart.invRadial h
  change ConeChart.invRadial (ConeChart.radial (uv p)) =
    ConeChart.invRadial (ConeChart.radial (uv q)) at H
  simpa only [ConeChart.inv_radial] using H

theorem chart_inj (j : Fin 6) : InjOn (chart j) square := by
  intro p hp q hq h
  rw [← chartIso_apply,← chartIso_apply] at h
  exact baseChart_inj hp hq ((chartIso j).injective h)

/-- Unique largest coordinate in absolute value and its sign on each face. -/
def faceAxis (j : Fin 6) : Fin 3 := ⟨j.val/2, by omega⟩
def facePositive (j : Fin 6) : Prop := j.val%2=0

theorem chart_dominant (j : Fin 6) {p : P} (hp : p∈openSquare) :
    (∀ i : Fin 3, i ≠ faceAxis j →
      |chart j p i| < |chart j p (faceAxis j)|) ∧
    (facePositive j → 0 < chart j p (faceAxis j)) ∧
    (¬ facePositive j → chart j p (faceAxis j) < 0) := by
  obtain ⟨hu,hv⟩ := uv_strict hp
  have hl := L_pos p
  have hu' : |u p / L p| < 1 / L p := by
    rw [abs_div,abs_of_pos hl]
    exact (div_lt_div_iff_of_pos_right hl).mpr hu
  have hv' : |v p / L p| < 1 / L p := by
    rw [abs_div,abs_of_pos hl]
    exact (div_lt_div_iff_of_pos_right hl).mpr hv
  have hx : 0 < 1 / L p := by positivity
  constructor
  · intro i hi
    fin_cases j <;> fin_cases i <;>
      simp [chart,faceAxis,Matrix.cons_val_zero,abs_of_pos hl,abs_neg] at hi ⊢ <;>
      first | simpa [one_div] using hu' | simpa [one_div] using hv'
  constructor <;> intro H <;> fin_cases j <;>
    simp [chart,faceAxis,facePositive,Matrix.cons_val_zero] at H ⊢ <;>
    linarith

theorem chart_open_disjoint {j k : Fin 6} (hne : j ≠ k) :
    Disjoint (chart j '' openSquare) (chart k '' openSquare) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,he⟩ := hy
  obtain ⟨Hjp,Hjpos,Hjneg⟩ := chart_dominant j hp
  obtain ⟨Hkp,Hkpos,Hkneg⟩ := chart_dominant k hq
  by_cases haxis : faceAxis j = faceAxis k
  · have Hpos : facePositive j ↔ ¬ facePositive k := by
      fin_cases j <;> fin_cases k <;> simp [faceAxis,facePositive] at haxis hne ⊢
    by_cases hj : facePositive j
    · have h1 := Hjpos hj
      have h2 := Hkneg (Hpos.mp hj)
      rw [he,← haxis] at h2
      linarith
    · have h1 := Hjneg hj
      have hk : facePositive k := by by_contra hk; exact hj (Hpos.mpr hk)
      have h2 := Hkpos hk
      rw [he,← haxis] at h2
      linarith
  · have H1 := Hjp (faceAxis k) (Ne.symm haxis)
    have H2 := Hkp (faceAxis j) haxis
    rw [he] at H2
    exact (not_lt_of_ge H1.le) H2

theorem sigma_iso_image (g : E ≃ₗᵢ[ℝ] E) (s : Set E)
    (hs : MeasurableSet s) :
    ConeChart.sigma (g '' s) = ConeChart.sigma s := by
  have hm : MeasurableSet (g '' s) := g.toMeasurableEquiv.measurableSet_image.mpr hs
  rw [ConeChart.sigma,Measure.map_apply measurable_subtype_coe hm,
    Measure.map_apply measurable_subtype_coe hs]
  let μ := (volume : Measure E).toSphere
  let G := DistanceVariance.Height3.sphereMap g
  have H := (DistanceVariance.Height3.sphereMap_preserving g).smul_measure (μ univ)⁻¹
  have he : G ⁻¹' (Subtype.val ⁻¹' (g '' s)) = Subtype.val ⁻¹' s := by
    ext x
    change g (x:E) ∈ g '' s ↔ (x:E) ∈ s
    exact ⟨fun h ↦ by obtain ⟨y,hy,he⟩ := h; simpa only [g.injective he] using hy,
      fun h ↦ mem_image_of_mem g h⟩
  rw [← H.measure_preimage_equiv (Subtype.val ⁻¹' (g '' s)),he]

/-- Every face is the image of the base face by an actual surface-area
preserving Euclidean isometry. -/
theorem chart_image_meas (j : Fin 6) (s : Set P) (hs : MeasurableSet (baseChart '' s)) :
    MeasurableSet (chart j '' s) := by
  have he : chart j '' s = chartIso j '' (baseChart '' s) := by
    rw [image_image]
    congr 1
    funext p
    exact (chartIso_apply j p).symm
  rw [he]
  exact (chartIso j).toMeasurableEquiv.measurableSet_image.mpr hs

theorem chart_image_measure (j : Fin 6) (s : Set P)
    (hs : MeasurableSet (baseChart '' s)) :
    ConeChart.sigma (chart j '' s) = ConeChart.sigma (baseChart '' s) := by
  have he : chart j '' s = chartIso j '' (baseChart '' s) := by
    rw [image_image]
    congr 1
    funext p
    exact (chartIso_apply j p).symm
  rw [he,sigma_iso_image _ _ hs]

#print axioms chart_inj
#print axioms chart_open_disjoint
#print axioms chart_image_measure
end SphereSequence.CubeCharts
