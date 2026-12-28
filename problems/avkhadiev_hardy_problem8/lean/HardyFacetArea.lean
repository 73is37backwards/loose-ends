module
public import problems.avkhadiev_hardy_problem8.lean.HardyDiskArea
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Measure Set Matrix
open scoped ENNReal BigOperators
namespace HardyFacetArea
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def coeff (a b c s t : ℝ) : ℝ := (a*s+b*t)/(1-c)

def frame (a b c : ℝ) (x : Plane) : Space :=
  WithLp.toLp 2 ![x 0-a*coeff a b c (x 0) (x 1),
    x 1-b*coeff a b c (x 0) (x 1),(1-c)*coeff a b c (x 0) (x 1)]

def projectionMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1-a^2/(1-c), -a*b/(1-c); -a*b/(1-c), 1-b^2/(1-c)]

/-- Explicit rational Householder tangent frame is length preserving. -/
theorem frame_sq (a b c s t : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<1) :
    (s-a*coeff a b c s t)^2+(t-b*coeff a b c s t)^2+
      ((1-c)*coeff a b c s t)^2=s^2+t^2 := by
  let k := coeff a b c s t
  have hk : k*(1-c)=a*s+b*t := by
    dsimp [k,coeff]
    exact div_mul_cancel₀ _ (by linarith)
  have he : a^2+b^2+(1-c)^2=2*(1-c) := by nlinarith
  change (s-a*k)^2+(t-b*k)^2+((1-c)*k)^2=_
  calc
    _ = s^2+t^2-2*k*(a*s+b*t)+k^2*(a^2+b^2+(1-c)^2) := by ring
    _ = _ := by rw [he,← hk]; ring

theorem coeff_sub (a b c s t u v : ℝ) :
    coeff a b c (s-u) (t-v)=coeff a b c s t-coeff a b c u v := by
  unfold coeff
  rw [← sub_div]
  congr 1
  ring

theorem frame_sub (a b c : ℝ) (x y : Plane) :
    frame a b c (x-y)=frame a b c x-frame a b c y := by
  ext i
  fin_cases i <;> simp [frame,coeff_sub] <;> ring

theorem frame_isometry (a b c : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<1) :
    Isometry (frame a b c) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← frame_sub]
  have hs : ‖frame a b c (x-y)‖^2=‖x-y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three,Fin.sum_univ_two]
    exact frame_sq a b c ((x-y) 0) ((x-y) 1) hu hc
  nlinarith [norm_nonneg (frame a b c (x-y)),norm_nonneg (x-y)]

/-- The frame lies in the actual tangent plane normal to (a,b,c). -/
theorem frame_tangent (a b c : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<1) (x : Plane) :
    a*(frame a b c x) 0+b*(frame a b c x) 1+c*(frame a b c x) 2=0 := by
  let s := x 0
  let t := x 1
  let k := coeff a b c s t
  have hk : k*(1-c)=a*s+b*t := by
    dsimp [k,coeff]
    exact div_mul_cancel₀ _ (by linarith)
  have he : a^2+b^2-c*(1-c)=1-c := by nlinarith
  change a*(s-a*k)+b*(t-b*k)+c*((1-c)*k)=0
  calc
    _ = a*s+b*t-k*(a^2+b^2-c*(1-c)) := by ring
    _ = 0 := by rw [he,← hk]; ring

/-- Exact projected two-dimensional determinant. Since c=-q<0, it is q. -/
theorem projection_det (a b c : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<1) :
    (projectionMatrix a b c).det = -c := by
  rw [Matrix.det_fin_two]
  simp [projectionMatrix]
  field_simp [show 1-c≠0 by linarith]
  linear_combination (c-1)*hu

def horiz (x : Space) : Fin 2 → ℝ := ![x 0,x 1]

theorem frame_projection (a b c : ℝ) (x : Plane) :
    horiz (frame a b c x) = (projectionMatrix a b c).mulVec (WithLp.ofLp x) := by
  funext i
  fin_cases i <;> simp [horiz,frame,projectionMatrix,Matrix.mulVec, dotProduct,Fin.sum_univ_two,coeff] <;> ring

/-- Lebesgue area of the chart over an arbitrary measurable horizontal region,
using the actual projected matrix and its determinant. -/
theorem chart_volume (a b c : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<0)
    (K : Set (Fin 2 → ℝ)) (hK : MeasurableSet K) :
    volume {x : Plane | horiz (frame a b c x) ∈ K} =
      ENNReal.ofReal ((-c)⁻¹) * volume K := by
  let M := projectionMatrix a b c
  have hdet : M.det=-c := projection_det a b c hu (by linarith)
  have hdet' : M.det≠0 := by rw [hdet]; linarith
  have heq : {x : Plane | horiz (frame a b c x)∈K} =
      WithLp.ofLp ⁻¹' ((Matrix.toLin' M) ⁻¹' K) := by
    ext x
    change horiz (frame a b c x)∈K ↔ _
    rw [frame_projection]
    rfl
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (((Matrix.toLin' M).continuous_of_finiteDimensional.measurable hK).nullMeasurableSet)]
  rw [← Measure.map_apply ((Matrix.toLin' M).continuous_of_finiteDimensional.measurable) hK,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet',smul_apply,hdet,abs_of_pos (inv_pos.mpr (neg_pos.mpr hc))]
  rfl

local instance : (μH[2] : Measure Plane).IsAddHaarMeasure := by
  simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Plane)

/-- Normalized two-dimensional Hausdorff measure agrees with Haar measure on
the model Euclidean plane. This is the intrinsic Euclidean area. -/
def intrinsicArea (X : Type*) [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  Measure.addHaarScalarFactor (volume : Measure Plane) (μH[2] : Measure Plane) • μH[2]

theorem intrinsicArea_plane : intrinsicArea Plane = volume := by
  unfold intrinsicArea
  rw [← isAddLeftInvariant_eq_smul]

theorem intrinsicArea_image {f : Plane → Space} (hf : Isometry f) (s : Set Plane) :
    intrinsicArea Space (f '' s) = intrinsicArea Plane s := by
  simp_rw [intrinsicArea,smul_apply]
  rw [Isometry.hausdorffMeasure_image hf (by simp)]

/-- Intrinsic Euclidean 2-dimensional area of that actual tangent-plane region. -/
theorem facet_area (a b c : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<0)
    (K : Set (Fin 2 → ℝ)) (hK : MeasurableSet K) :
    intrinsicArea Space (frame a b c '' {x : Plane | horiz (frame a b c x)∈K}) =
      ENNReal.ofReal ((-c)⁻¹)*volume K := by
  rw [intrinsicArea_image (frame_isometry a b c hu (by linarith)),intrinsicArea_plane]
  exact chart_volume a b c hu hc K hK

def graphPoint (a b c d : ℝ) (x : Plane) : Space :=
  WithLp.toLp 2 ![x 0,x 1,d+(a*x 0+b*x 1)/(-c)]

def affineFrame (a b c d : ℝ) (x : Plane) : Space :=
  frame a b c x + HardySphereNormals.axis d

theorem affineFrame_isometry (a b c d : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<1) :
    Isometry (affineFrame a b c d) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [← (frame_isometry a b c hu hc).dist_eq x y]
  simp [affineFrame,dist_eq_norm]

theorem affineFrame_graph (a b c d : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<0)
    (x : Plane) :
    affineFrame a b c d x =
      graphPoint a b c d (WithLp.toLp 2 (horiz (frame a b c x))) := by
  have ht := frame_tangent a b c hu (by linarith) x
  have hcz : c≠0 := by linarith
  ext i
  fin_cases i
  · simp [affineFrame,graphPoint,horiz,HardySphereNormals.axis]
  · simp [affineFrame,graphPoint,horiz,HardySphereNormals.axis]
  · change (frame a b c x) 2+d=d+(a*(frame a b c x) 0+b*(frame a b c x) 1)/(-c)
    field_simp [hcz]
    linarith

theorem horizontal_surjective (a b c : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<0) :
    Function.Surjective (fun x : Plane => WithLp.toLp 2 (horiz (frame a b c x))) := by
  let M := projectionMatrix a b c
  have hd : M.det≠0 := by rw [projection_det a b c hu (by linarith)]; linarith
  let L := Matrix.toLin' M
  have hd' : LinearMap.det L≠0 := by dsimp [L]; rwa [LinearMap.det_toLin']
  let E := L.equivOfDetNeZero hd'
  intro y
  refine ⟨WithLp.toLp 2 (E.symm (WithLp.ofLp y)),?_⟩
  change WithLp.toLp 2 (horiz (frame a b c (WithLp.toLp 2 (E.symm (WithLp.ofLp y)))))=y
  rw [frame_projection]
  change WithLp.toLp 2 (E (E.symm (WithLp.ofLp y)))=y
  simp

/-- Entire graph over a horizontal measurable set has precisely intrinsic area
1/q times its Euclidean planar volume, not merely a chart subset. -/
theorem graph_area (a b c d : ℝ) (hu : a^2+b^2+c^2=1) (hc : c<0)
    (K : Set Plane) (hK : MeasurableSet K) :
    intrinsicArea Space (graphPoint a b c d '' K) =
      ENNReal.ofReal ((-c)⁻¹)*volume K := by
  let K' : Set (Fin 2 → ℝ) := WithLp.toLp 2 ⁻¹' K
  have hK' : MeasurableSet K' := (PiLp.volume_preserving_toLp (Fin 2)).measurable hK
  have hKvol : volume K'=volume K := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hK.nullMeasurableSet
  have heq : graphPoint a b c d '' K =
      affineFrame a b c d '' {x : Plane | horiz (frame a b c x)∈K'} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := horizontal_surjective a b c hu hc x
      change WithLp.toLp 2 (horiz (frame a b c y))=x at hy
      exact ⟨y,by change WithLp.toLp 2 (horiz (frame a b c y))∈K; rwa [hy],
        by rw [affineFrame_graph a b c d hu hc,hy]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨WithLp.toLp 2 (horiz (frame a b c y)),hy,(affineFrame_graph a b c d hu hc y).symm⟩
  rw [heq,intrinsicArea_image (affineFrame_isometry a b c d hu (by linarith)),intrinsicArea_plane,
    chart_volume a b c hu hc K' hK',hKvol]

#print axioms affineFrame_isometry
#print axioms affineFrame_graph
#print axioms horizontal_surjective
#print axioms graph_area
#print axioms frame_sq
#print axioms frame_isometry
#print axioms frame_tangent
#print axioms projection_det
#print axioms frame_projection
#print axioms chart_volume
#print axioms facet_area
end
end HardyFacetArea

end AvkhadievHardyProblem8
