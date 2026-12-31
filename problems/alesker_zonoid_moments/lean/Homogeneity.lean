module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
namespace AleskerMoment
open scoped BigOperators Pointwise Topology
open Finset MvPolynomial Finsupp MeasureTheory
noncomputable section

/-- Common scaling of the weights is exactly dilation of the Minkowski sum. -/
theorem weightedSum_common_scale {d m:ℕ} (K:Fin m→Set (Vec d))
    (lam:Fin m→ℝ) (t:ℝ) :
    weightedSum K (fun i=>t*lam i)=t • weightedSum K lam := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨∑i,lam i•z i,⟨z,hz,rfl⟩,?_⟩
    change t • (∑ i,lam i•z i)=∑ i,(t*lam i)•z i
    rw [Finset.smul_sum]
    simp [mul_smul]
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨z,hz,?_⟩
    change t • (∑ i,lam i•z i)=∑ i,(t*lam i)•z i
    rw [Finset.smul_sum]
    simp [mul_smul]

theorem directionalWeight_scale {d:ℕ} (e:Vec d) (q:ℕ) (t:ℝ)(x:Vec d) :
    directionalWeight e q (t•x)=t^(2*q)*directionalWeight e q x := by
  unfold directionalWeight
  have H : (∑j,e j*(t•x) j)=t*(∑j,e j*x j):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    simp [Pi.smul_apply,smul_eq_mul]
    ring
  rw [H,mul_pow]

/-- Literal change of variables under common positive dilation; the
Lebesgue scaling theorem in Mathlib applies also to nonintegrable functions
under the usual integral convention. -/
theorem directionalMoment_common_scale {d m:ℕ} (K:Fin m→Set (Vec d))
    (e:Vec d) (q:ℕ) (lam:Fin m→ℝ) {t:ℝ} (ht:0<t) :
    (∫ x in weightedSum K (fun i=>t*lam i),directionalWeight e q x)=
      t^(d+2*q)*(∫ x in weightedSum K lam,directionalWeight e q x) := by
  have H := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ:= (volume : Measure (Vec d))) (directionalWeight e q) (weightedSum K lam) ht
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at H
  have hL : (∫ x in weightedSum K lam,directionalWeight e q (t•x))=
      t^(2*q)*(∫ x in weightedSum K lam,directionalWeight e q x):=by
    simp_rw [directionalWeight_scale]
    rw [integral_const_mul]
  rw [hL,←weightedSum_common_scale,smul_eq_mul] at H
  have hT : t^d≠0:=pow_ne_zero _ ht.ne'
  have he : t^d*(t^(2*q)*(∫ x in weightedSum K lam,directionalWeight e q x))=
      ∫ x in weightedSum K (fun i=>t*lam i),directionalWeight e q x := by
    rw [H]
    field_simp [hT]
  rw [←he,pow_add,mul_assoc]

/-- Algebraic scaling of each polynomial coefficient. -/
def scaledPoly {ι:Type*} (P:MvPolynomial ι ℝ) (t:ℝ):MvPolynomial ι ℝ :=
  ∑ α∈P.support,monomial α (P.coeff α*t^(α.sum fun _ k=>k))

theorem coeff_scaledPoly {ι:Type*} (P:MvPolynomial ι ℝ) (t:ℝ)(α:ι→₀ℕ) :
    (scaledPoly P t).coeff α=P.coeff α*t^(α.sum fun _ k=>k) := by
  classical
  by_cases h:α∈P.support
  · simp [scaledPoly,coeff_monomial,Finset.sum_ite_eq',h]
  · have H:P.coeff α=0:=MvPolynomial.notMem_support_iff.mp h
    simp [scaledPoly,coeff_monomial,Finset.sum_ite_eq',h,H]

theorem eval_scaledPoly {ι:Type*} (P:MvPolynomial ι ℝ) (t:ℝ)(x:ι→ℝ) :
    MvPolynomial.eval x (scaledPoly P t)=MvPolynomial.eval (fun i=>t*x i) P := by
  classical
  conv_rhs => rw [P.as_sum]
  unfold scaledPoly
  simp only [map_sum,eval_monomial]
  apply sum_congr rfl
  intro α hα
  unfold Finsupp.prod Finsupp.sum
  simp_rw [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

/-- The diagonal scaling identity at t=2 already forces all coefficients
outside the homogeneous degree to vanish. -/
theorem coeff_zero_of_scale_two {ι:Type*} (P:MvPolynomial ι ℝ) {N:ℕ}
    (h:∀ x:ι→ℝ,(∀i,0≤x i)→MvPolynomial.eval (fun i=>2*x i) P=2^N*MvPolynomial.eval x P)
    (α:ι→₀ℕ) (hα:α.sum (fun _ k=>k)≠N) : P.coeff α=0 := by
  have he:scaledPoly P 2=C (2^N)*P:=by
    apply polynomial_ext_nonnegative
    intro x hx
    rw [eval_scaledPoly,h x hx,map_mul,eval_C]
  have H:=congrArg (fun Q:MvPolynomial ι ℝ=>Q.coeff α) he
  rw [coeff_scaledPoly,coeff_C_mul] at H
  have hpow : (2:ℝ)^(α.sum fun _ k=>k)≠2^N := by
    exact fun hP=>hα (pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hP)
  by_contra! hne
  have H' : (P.coeff α)*((2:ℝ)^(α.sum fun _ k=>k)-2^N)=0:=by linarith
  exact (mul_ne_zero hne (sub_ne_zero.mpr hpow)) H'

theorem directionalMoment_coeff_zero {d m q:ℕ} (K:Fin m→Set (Vec d)) (e:Vec d)
    (P:MvPolynomial (Fin m) ℝ) (hP:MomentPoly K (directionalWeight e q) P)
    (α:Fin m→₀ℕ) (hα:α.sum (fun _ k=>k)≠d+2*q) : P.coeff α=0 := by
  apply coeff_zero_of_scale_two P (N:=d+2*q) _ α hα
  intro x hx
  rw [hP (fun i=>2*x i) (fun i=>mul_nonneg (by norm_num) (hx i)),hP x hx]
  exact directionalMoment_common_scale K e q x (by norm_num)

end
#print axioms directionalMoment_common_scale
#print axioms directionalMoment_coeff_zero
end AleskerMoment
