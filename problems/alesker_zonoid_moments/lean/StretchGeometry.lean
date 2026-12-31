module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
@[expose] public section
open scoped BigOperators Topology
open Finset Filter MeasureTheory MvPolynomial
namespace AleskerMoment
noncomputable section

private theorem stretch_weightedSum_coeff {d m : ℕ} (U : Fin m → Vec d)
    (x : Fin m → ℝ) (z : Vec d) :
    z ∈ weightedSum (fun i=>centeredSegment (U i)) x ↔
    ∃ t : Fin m → ℝ, (∀ i, -1 ≤ t i ∧ t i ≤ 1) ∧
      z = ∑ i, (x i*t i) • U i := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose t ht ht' hEq using hv
    refine ⟨t,fun i=>⟨ht i,ht' i⟩,?_⟩
    apply sum_congr rfl
    intro i hi
    rw [hEq i,smul_smul]
  · rintro ⟨t,ht,rfl⟩
    refine ⟨fun i=>t i • U i,fun i=>⟨t i,(ht i).1,(ht i).2,rfl⟩,?_⟩
    simp_rw [smul_smul]

private theorem stretch_weightedSum_compact {d m : ℕ} (U : Fin m → Vec d)
    (x : Fin m → ℝ) : IsCompact (weightedSum (fun i=>centeredSegment (U i)) x) := by
  let C : Set (Fin m→ℝ) := Set.univ.pi (fun _=>Set.Icc (-1:ℝ) 1)
  let f : (Fin m→ℝ) → Vec d := fun t=>∑ i,(x i*t i) • U i
  have he : weightedSum (fun i=>centeredSegment (U i)) x = f '' C := by
    ext z
    rw [stretch_weightedSum_coeff]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i _=>ht i,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i=>ht i (Set.mem_univ _),rfl⟩
  rw [he]
  exact (isCompact_univ_pi (fun _ : Fin m=>isCompact_Icc)).image (by fun_prop)

private def stretchDiag (M:ℝ) : Vec 3 := fun i=>if i=0 then M else 1
private def stretchMap (M:ℝ) : Vec 3 →ₗ[ℝ] Vec 3 := (Matrix.diagonal (stretchDiag M)).toLin'
def stretchU {m:ℕ} (M:ℝ) (U:Fin m→Vec 3) : Fin m→Vec 3 :=
  fun i j=>if j=0 then M*U i j else U i j
def stretchMixed (q j:ℕ) (z:Vec 3):ℝ := z 0^(2*j)*(z 1^2+z 2^2)^(q-j)

private theorem stretchMap_apply (M:ℝ) (z:Vec 3) (i:Fin 3) :
    stretchMap M z i = if i=0 then M*z i else z i := by
  rw [stretchMap,Matrix.diagonal_toLin']
  by_cases hi:i=0 <;> simp [stretchDiag,LinearMap.pi_apply,LinearMap.smul_apply,hi]

private theorem stretchMap_coeff {m:ℕ} (M:ℝ) (U:Fin m→Vec 3)
    (x t:Fin m→ℝ) : stretchMap M (∑ i,(x i*t i) • U i)=∑ i,(x i*t i) • stretchU M U i := by
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_smul]
  congr 1
  funext j
  exact stretchMap_apply M (U i) j

private theorem stretch_sum_image {m:ℕ} (M:ℝ) (U:Fin m→Vec 3) (x:Fin m→ℝ) :
    weightedSum (fun i=>centeredSegment (stretchU M U i)) x =
      (stretchMap M) '' weightedSum (fun i=>centeredSegment (U i)) x := by
  ext z
  rw [stretch_weightedSum_coeff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨∑ i,(x i*t i) • U i,(stretch_weightedSum_coeff U x _).mpr ⟨t,ht,rfl⟩,?_⟩
    exact stretchMap_coeff M U x t
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨t,ht,rfl⟩:=(stretch_weightedSum_coeff U x a).mp ha
    exact ⟨t,ht,stretchMap_coeff M U x t⟩

private theorem stretchMap_injective {M:ℝ} (hM:0<M) : Function.Injective (stretchMap M) := by
  intro z w h
  funext i
  have H:=congrFun h i
  rw [stretchMap_apply,stretchMap_apply] at H
  by_cases hi:i=0
  · simpa [hi,hM.ne'] using H
  · simpa [hi] using H

private theorem stretchMap_continuous (M:ℝ) : Continuous (stretchMap M) := by
  apply continuous_pi
  intro i
  by_cases hi:i=0
  · have H : (fun z:Vec 3=>stretchMap M z i) = (fun z=>M*z i) := by
      funext z
      rw [stretchMap_apply,ite_eq_left hi]
    rw [H]
    fun_prop
  · have H : (fun z:Vec 3=>stretchMap M z i) = (fun z=>z i) := by
      funext z
      rw [stretchMap_apply,ite_eq_right hi]
    rw [H]
    exact continuous_apply i

private theorem stretchMap_volume {M:ℝ} (hM:0<M) :
    Measure.map (stretchMap M) volume=ENNReal.ofReal M⁻¹ • (volume:Measure (Vec 3)) := by
  have hd:Matrix.det (Matrix.diagonal (stretchDiag M))=M:=by
    rw [Matrix.det_diagonal,Fin.prod_univ_three]
    simp [stretchDiag]
  have H:=Real.map_matrix_volume_pi_eq_smul_volume_pi (M:=Matrix.diagonal (stretchDiag M)) (hd.symm ▸ hM.ne')
  rw [hd,abs_of_pos (inv_pos.mpr hM)] at H
  exact H

/-- Actual change of variables for stretching the first coordinate in
three dimensions. The determinant is precisely M, including for
lower-dimensional zonotopes whose Lebesgue integrals vanish. -/
theorem stretch_change_geometry (m q:ℕ) (U:Fin m→Vec 3) (M:ℝ) (x:Fin m→ℝ)
    (hM:0<M) (_hx:∀i,0≤x i) :
    (∫ z in weightedSum (fun i=>centeredSegment (stretchU M U i)) x,radialWeight q z)=
      M*∑ j∈range (q+1),((q.choose j:ℝ)*M^(2*j))*
        (∫ z in weightedSum (fun i=>centeredSegment (U i)) x,stretchMixed q j z) := by
  let K:=weightedSum (fun i=>centeredSegment (U i)) x
  let L:=weightedSum (fun i=>centeredSegment (stretchU M U i)) x
  let f:=stretchMap M
  have hK:IsCompact K:=stretch_weightedSum_compact U x
  have hL:IsCompact L:=stretch_weightedSum_compact (stretchU M U) x
  have hEq:L=f '' K:=stretch_sum_image M U x
  have hpre:f ⁻¹' L=K:=by rw [hEq,Set.preimage_image_eq _ (stretchMap_injective hM)]
  have hRad:Continuous (radialWeight (d:=3) q):=by unfold radialWeight; fun_prop
  have hcv:=setIntegral_map (μ:=volume) (g:=f) (f:=radialWeight (d:=3) q)
      hL.measurableSet hRad.aestronglyMeasurable (stretchMap_continuous M).aemeasurable
  have hmap:Measure.map f volume=ENNReal.ofReal M⁻¹ • (volume:Measure (Vec 3)):=stretchMap_volume hM
  rw [hmap,hpre,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),smul_eq_mul] at hcv
  have htransform:(∫ z in L,radialWeight q z)=M*(∫ z in K,radialWeight q (f z)):=by
    rw [←hcv,←mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]
  let F : ℕ→Vec 3→ℝ:=fun j z=>((q.choose j:ℝ)*M^(2*j))*stretchMixed q j z
  have hF : ∀j,Continuous (F j):=by intro j; unfold F stretchMixed; fun_prop
  have hsum : ∀z:Vec 3,radialWeight q (f z)=∑j∈range (q+1),F j z:=by
    intro z
    rw [radialWeight,Fin.sum_univ_three]
    dsimp [f]
    have he1:((1:Fin 3)≠0):=by decide
    have he2:((2:Fin 3)≠0):=by decide
    have H0 : stretchMap M z 0 = M*z 0 := by simp [stretchMap_apply]
    have H1 : stretchMap M z 1 = z 1 := by rw [stretchMap_apply,ite_eq_right he1]
    have H2 : stretchMap M z 2 = z 2 := by rw [stretchMap_apply,ite_eq_right he2]
    rw [H0,H1,H2]
    rw [show (M*z 0)^2+z 1^2+z 2^2=(M*z 0)^2+(z 1^2+z 2^2) by ring,add_pow]
    apply sum_congr rfl
    intro j hj
    dsimp [F,stretchMixed]
    rw [←pow_mul,mul_pow]
    ring
  have hsplit:(∫ z in K,radialWeight q (f z))=∑j∈range (q+1),∫ z in K,F j z:=by
    simp_rw [hsum]
    exact integral_finsetSum _ (fun j _=>(hF j).continuousOn.integrableOn_compact hK)
  change (∫ z in L,radialWeight q z)=_
  rw [htransform,hsplit]
  congr 1
  apply sum_congr rfl
  intro j hj
  unfold F
  rw [integral_const_mul]

end
#print axioms stretch_change_geometry
end AleskerMoment
