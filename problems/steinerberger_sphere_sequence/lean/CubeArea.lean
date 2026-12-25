module

public import problems.steinerberger_sphere_sequence.lean.CubeCDF
public import problems.steinerberger_sphere_sequence.lean.ConeChart
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


noncomputable section
set_option maxHeartbeats 500000
open Set Metric WithLp MeasureTheory MeasureTheory.Measure
open scoped Real Topology ContDiff ENNReal
namespace SphereSequence.CubeCharts

lemma UV_diff (p:P) : DifferentiableAt ℝ UV p := by
  have hfst : DifferentiableAt ℝ (fun q:P=>U q.1) p :=
    (U_deriv p.1).differentiableAt.comp p differentiableAt_fst
  have hsnd : DifferentiableAt ℝ (fun q:P=>V q.1 q.2) p := by
    unfold V
    have h₁ : DifferentiableAt ℝ (fun q:P=>2+q.1^2) p := by fun_prop
    have h₂ : DifferentiableAt ℝ (fun q:P=>1+q.1^2+q.2^2) p := by fun_prop
    have hx : DifferentiableAt ℝ (fun q:P=>Real.sqrt (2+q.1^2)) p := (Real.hasDerivAt_sqrt (by positivity : 2+p.1^2≠0)).differentiableAt.comp p h₁
    have hy : DifferentiableAt ℝ (fun q:P=>Real.sqrt (1+q.1^2+q.2^2)) p := (Real.hasDerivAt_sqrt (by positivity : 1+p.1^2+p.2^2≠0)).differentiableAt.comp p h₂
    have hd : DifferentiableAt ℝ (fun q:P=>2*Real.sqrt (1+q.1^2+q.2^2)) p := hy.const_mul 2
    have hn : DifferentiableAt ℝ (fun q:P=>Real.sqrt (2+q.1^2)*q.2) p := hx.mul differentiableAt_snd
    have hh : DifferentiableAt ℝ (fun q:P=>Real.sqrt (2+q.1^2)*q.2/(2*Real.sqrt (1+q.1^2+q.2^2))) p := by
      have hi := hd.inv (show 2*Real.sqrt (1+p.1^2+p.2^2)≠0 by positivity)
      have he : (fun q:P=>Real.sqrt (2+q.1^2)*q.2/(2*Real.sqrt (1+q.1^2+q.2^2))) =
          ((fun q:P=>Real.sqrt (2+q.1^2)*q.2) * (fun q:P=>2*Real.sqrt (1+q.1^2+q.2^2))⁻¹) := by
        funext q; simp [div_eq_mul_inv]
      rw [he]
      exact hn.mul hi
    exact hh.const_add (1/2)
  exact hfst.prodMk hsnd

lemma UV_cont : Continuous UV := continuous_iff_continuousAt.mpr (fun p=>(UV_diff p).continuousAt)
lemma UV_meas : Measurable UV := UV_cont.measurable

lemma UV_deriv_col0 (p : P) : (fderiv ℝ UV p (1,0)).1 =
    3/(Real.pi*(1+p.1^2)*Real.sqrt (2+p.1^2)) := by
  have h : HasDerivAt (fun x:ℝ=>(x,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have H := (UV_diff p).hasFDerivAt.comp_hasDerivAt p.1 h
  have H' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 H
  have hU : HasDerivAt U (fderiv ℝ UV p (1,0)).1 p.1 := by
    convert H' using 1 <;> rfl
  exact hU.unique (U_deriv p.1)

lemma UV_deriv_col1 (p : P) : (fderiv ℝ UV p (0,1)).1=0 ∧
    (fderiv ℝ UV p (0,1)).2 = Real.sqrt (2+p.1^2)*(1+p.1^2)/(2*(Real.sqrt (1+p.1^2+p.2^2))^3) := by
  have h : HasDerivAt (fun y:ℝ=>(p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  have H := (UV_diff p).hasFDerivAt.comp_hasDerivAt p.2 h
  have H' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 H
  have H'' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 H
  have hU : HasDerivAt (fun _ : ℝ=>U p.1) (fderiv ℝ UV p (0,1)).1 p.2 := by
    convert H' using 1 <;> rfl
  have hV : HasDerivAt (V p.1) (fderiv ℝ UV p (0,1)).2 p.2 := by
    convert H'' using 1 <;> rfl
  exact ⟨hU.unique (hasDerivAt_const _ _),hV.unique (V_deriv p.1 p.2)⟩

/-- The standard Cartesian basis, keeping determinant computation in product space. -/
def stdBasis : Module.Basis (Fin 2) ℝ P := (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
lemma stdBasis0 : stdBasis 0 = (1,0) := by
  ext <;> simp [stdBasis,LinearEquiv.finTwoArrow]
lemma stdBasis1 : stdBasis 1 = (0,1) := by
  ext <;> simp [stdBasis,LinearEquiv.finTwoArrow]
lemma repr0 (p:P) : stdBasis.repr p 0=p.1 := by
  simp [stdBasis,LinearEquiv.finTwoArrow]
lemma repr1 (p:P) : stdBasis.repr p 1=p.2 := by
  simp [stdBasis,LinearEquiv.finTwoArrow]

lemma UV_det (p:P) : (fderiv ℝ UV p).det=3/(2*Real.pi*(ConeChart.radLen p)^3) := by
  change LinearMap.det (fderiv ℝ UV p).toLinearMap=_
  rw [← LinearMap.det_toMatrix stdBasis,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,stdBasis0,stdBasis1,repr0,repr1,ContinuousLinearMap.coe_coe]
  rw [UV_deriv_col0, (UV_deriv_col1 p).1,(UV_deriv_col1 p).2,zero_mul,sub_zero]
  unfold ConeChart.radLen
  field_simp [Real.pi_ne_zero,show Real.sqrt (2+p.1^2)≠0 by positivity,show (1+p.1^2)≠0 by positivity]

lemma UV_det_density (p:P) : |(fderiv ℝ UV p).det| = 6*(ConeChart.density p/(4*Real.pi)) := by
  rw [UV_det,abs_of_nonneg (by have := ConeChart.radLen_pos p; positivity)]
  unfold ConeChart.density
  field_simp [Real.pi_ne_zero,(ConeChart.radLen_pos p).ne']
  ring

lemma UV_inj_raw : InjOn UV rawSquare := fun _p hp _q hq h => (uv_rightInv hp).symm.trans ((congrArg uv h).trans (uv_rightInv hq))

lemma uv_image_eq {B:Set P} (hB : B⊆square) : uv '' B = rawSquare ∩ UV ⁻¹' B := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨uv_mem_raw (hB hq),by change UV (uv q)∈B; rwa [UV_leftInv (hB hq)]⟩
  · intro hp
    exact ⟨UV p,hp.2,uv_rightInv hp.1⟩

lemma uv_image_meas {B:Set P} (hB : MeasurableSet B) (hBs : B⊆square) : MeasurableSet (uv '' B) := by
  rw [uv_image_eq hBs]
  exact (measurableSet_Icc.prod measurableSet_Icc).inter (hB.preimage UV_meas)

lemma baseChart_radial (p:P) : baseChart p = ConeChart.radial (uv p) := rfl
lemma chart0_radial (p:P) : chart 0 p = ConeChart.radial (uv p) := by simp [chart,uv,ConeChart.radial,ConeChart.radLen,L]

/-- Exact area of every measurable subset of the parameter square. The factor 1/6
comes from the triangular Jacobian, not an external surface-measure premise. -/
theorem baseChart_area (B:Set P) (hB:MeasurableSet B) (hBs:B⊆square) :
    ConeChart.sigma (chart 0 '' B) = (6:ℝ≥0∞)⁻¹ * volume B := by
  let A := uv '' B
  have hA : MeasurableSet A := uv_image_meas hB hBs
  have hAr : A⊆rawSquare := by rw [show A=uv '' B from rfl,uv_image_eq hBs]; exact inter_subset_left
  have hUV : UV '' A=B := by
    ext q; constructor
    · rintro ⟨p,⟨z,hz,rfl⟩,rfl⟩
      rwa [UV_leftInv (hBs hz)]
    · intro hq
      exact ⟨uv q,⟨q,hq,rfl⟩,UV_leftInv (hBs hq)⟩
  have H := lintegral_abs_det_fderiv_eq_addHaar_image (μ:=(volume:Measure P)) hA
    (fun p _=>(UV_diff p).hasFDerivAt.hasFDerivWithinAt) (UV_inj_raw.mono hAr)
  rw [hUV] at H
  have he : chart 0 '' B = ConeChart.radial '' A := by
    ext q; constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨uv p,⟨p,hp,rfl⟩,(chart0_radial p).symm⟩
    · rintro ⟨p,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,chart0_radial z⟩
  rw [he,ConeChart.sigma_radial A hA,←H]
  simp_rw [UV_det_density,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6)]
  rw [lintegral_const_mul _ ((ConeChart.density_meas.div_const (4*Real.pi)).ennreal_ofReal)]
  norm_num [ENNReal.ofReal_ofNat,←mul_assoc,ENNReal.inv_mul_cancel]


lemma baseChart_image_meas (B:Set P) (hB:MeasurableSet B) (hBs:B⊆square) : MeasurableSet (baseChart '' B) := by
  have he : baseChart '' B = ConeChart.radial '' (uv '' B) := by
    rw [image_image]
    rfl
  rw [he]
  exact ConeChart.radial_image_meas _ (uv_image_meas hB hBs)

lemma baseChart_area' (B:Set P) (hB:MeasurableSet B) (hBs:B⊆square) :
    ConeChart.sigma (baseChart '' B)=(6:ℝ≥0∞)⁻¹*volume B := by
  have he : chart 0 = baseChart := by funext p; simp [chart,baseChart]
  simpa only [he] using baseChart_area B hB hBs

#print axioms UV_det_density
#print axioms baseChart_area
end SphereSequence.CubeCharts
