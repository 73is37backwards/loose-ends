module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioSigns
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
open MeasureTheory Set
open scoped BigOperators
namespace Occupancy
noncomputable section
def fejerKernel (T x:ℝ) : ℝ :=
  ∫ θ in Icc (-T) T, (1-|θ|/T)*Real.cos (θ*x)
theorem fejer_formula (T:ℝ) (hT:0 < T) (x:ℝ) :
    fejerKernel T x = if x=0 then T else 2*(1-Real.cos (T*x))/(T*x^2) := by
  let f : ℝ→ℝ := fun θ => (1-|θ|/T)*Real.cos (θ*x)
  have hc : Continuous f := by unfold f; fun_prop
  have hminus : IntervalIntegrable f volume (-T) 0 := hc.intervalIntegrable _ _
  have hplus : IntervalIntegrable f volume 0 T := hc.intervalIntegrable _ _
  have he : fejerKernel T x = (∫ θ in (-T)..0,f θ)+(∫ θ in 0..T,f θ) := by
    unfold fejerKernel
    rw [intervalIntegral.integral_add_adjacent_intervals hminus hplus,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  rw [he]
  have h1 : (∫ θ in (-T)..0,f θ)=∫ θ in (-T)..0,(1+θ/T)*Real.cos (θ*x) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by linarith : -T≤0)] at hθ
    simp only [f,abs_of_nonpos hθ.2,neg_div,sub_neg_eq_add]
  have h2 : (∫ θ in 0..T,f θ)=∫ θ in 0..T,(1-θ/T)*Real.cos (θ*x) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hT.le] at hθ
    simp [f,abs_of_nonneg hθ.1]
  rw [h1,h2]
  by_cases hx:x=0
  · subst x
    simp only [mul_zero,Real.cos_zero,mul_one,ite_true]
    have hn : (∫ θ in (-T)..0,1+θ/T) = ((0:ℝ)+(0:ℝ)^2/(2*T))-((-T)+(-T)^2/(2*T)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ:ℝ=>θ+θ^2/(2*T))
      · intro θ _
        have H := (hasDerivAt_id θ).add (((hasDerivAt_id θ).pow 2).div_const (2*T))
        change HasDerivAt (fun t:ℝ=>t+t^2/(2*T)) _ θ at H
        convert H using 1
        simp only [id_eq]
        field_simp [hT.ne']
        ring
      · exact (by fun_prop : Continuous (fun θ:ℝ=>1+θ/T)).intervalIntegrable _ _
    have hp : (∫ θ in 0..T,1-θ/T) = (T-T^2/(2*T))-((0:ℝ)-(0:ℝ)^2/(2*T)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ:ℝ=>θ-θ^2/(2*T))
      · intro θ _
        have H := (hasDerivAt_id θ).sub (((hasDerivAt_id θ).pow 2).div_const (2*T))
        change HasDerivAt (fun t:ℝ=>t-t^2/(2*T)) _ θ at H
        convert H using 1
        simp only [id_eq]
        field_simp [hT.ne']
        ring
      · exact (by fun_prop : Continuous (fun θ:ℝ=>1-θ/T)).intervalIntegrable _ _
    rw [hn,hp]
    field_simp [hT.ne']
    ring
  · simp only [hx,ite_false]
    let Fm : ℝ→ℝ := fun θ => (1+θ/T)*Real.sin (θ*x)/x + Real.cos (θ*x)/(T*x^2)
    let Fp : ℝ→ℝ := fun θ => (1-θ/T)*Real.sin (θ*x)/x - Real.cos (θ*x)/(T*x^2)
    have hm : (∫ θ in (-T)..0,(1+θ/T)*Real.cos (θ*x)) = Fm 0-Fm (-T) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro θ _
        have hs := (Real.hasDerivAt_sin (θ*x)).comp θ ((hasDerivAt_id θ).mul_const x)
        have hcos := (Real.hasDerivAt_cos (θ*x)).comp θ ((hasDerivAt_id θ).mul_const x)
        have H := ((((hasDerivAt_const θ (1:ℝ)).add ((hasDerivAt_id θ).div_const T)).mul hs).div_const x).add (hcos.div_const (T*x^2))
        change HasDerivAt Fm _ θ at H
        convert H using 1
        simp only [Function.comp_apply,id_eq,Pi.add_apply,zero_add,one_mul]
        field_simp [hT.ne',hx]
        ring
      · exact (by fun_prop : Continuous (fun θ:ℝ=>(1+θ/T)*Real.cos (θ*x))).intervalIntegrable _ _
    have hp : (∫ θ in 0..T,(1-θ/T)*Real.cos (θ*x)) = Fp T-Fp 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro θ _
        have hs := (Real.hasDerivAt_sin (θ*x)).comp θ ((hasDerivAt_id θ).mul_const x)
        have hcos := (Real.hasDerivAt_cos (θ*x)).comp θ ((hasDerivAt_id θ).mul_const x)
        have H := ((((hasDerivAt_const θ (1:ℝ)).sub ((hasDerivAt_id θ).div_const T)).mul hs).div_const x).sub (hcos.div_const (T*x^2))
        change HasDerivAt Fp _ θ at H
        convert H using 1
        simp only [Function.comp_apply,id_eq,Pi.sub_apply,zero_sub,one_mul]
        field_simp [hT.ne',hx]
        ring
      · exact (by fun_prop : Continuous (fun θ:ℝ=>(1-θ/T)*Real.cos (θ*x))).intervalIntegrable _ _
    rw [hm,hp]
    simp [Fm,Fp,hT.ne',neg_mul,Real.cos_neg,Real.sin_neg]
    ring

theorem fejer_nonneg (T:ℝ) (hT:0 < T) (x:ℝ) : 0≤fejerKernel T x := by
  rw [fejer_formula T hT]
  split
  · exact hT.le
  · exact div_nonneg (by linarith [Real.cos_le_one (T*x)]) (by positivity)
theorem fejer_close (η:ℝ) (hη:0 < η) (x:ℝ) (hx:|x|≤η) :
    1 ≤ 4*η*fejerKernel (1/η) x := by
  have hT : 0 < (1:ℝ)/η := by positivity
  rw [fejer_formula _ hT]
  by_cases hx0:x=0
  · simp [hx0]
    field_simp
    norm_num
  · rw [ite_eq_right hx0]
    have huv : |1/η*x|≤1 := by
      rw [abs_mul,abs_of_nonneg hT.le,div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ hη).mpr (by simpa using hx)
    have hcos := Real.cos_le_one_sub_mul_cos_sq
      (x:=1/η*x) (huv.trans (by linarith [Real.two_le_pi]))
    have hpi : Real.pi^2≤16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
    have hden : 0 < (1:ℝ)/η*x^2 := by positivity
    have hc : (1/η*x)^2/8 ≤ 1-Real.cos (1/η*x) := by
      have hcoef : (1:ℝ)/8≤2/Real.pi^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (1/η*x))]
    have h₁ : (1:ℝ)/η/4 ≤ 2*(1-Real.cos (1/η*x))/((1/η)*x^2) := by
      apply (le_div_iff₀ hden).mpr
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h₁ (show 0≤4*η by positivity)
    have H : 4*η*(1/η/4)=1 := by field_simp
    rwa [H] at hmul
end
end Occupancy

