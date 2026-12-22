module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Occupancy
open MeasureTheory Set intervalIntegral Finset
open scoped BigOperators
noncomputable section

def recipTail {ι : Type*} [Fintype ι] (q ell : ι→ℝ) (s : ℝ) : ℝ :=
  ∑ i∈univ.filter (fun i=>s<ell i),q i

theorem intervalIntegrable_step {z t l : ℝ} (hzt:z≤t) (f : ℝ→ℝ)
    (hf : IntervalIntegrable f volume z t) :
    IntervalIntegrable ((Iio l).indicator f) volume z t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hzt] at hf ⊢
  exact hf.indicator measurableSet_Iio

theorem integral_Iio_le {z t l : ℝ} (h : l∈Icc z t) (f:ℝ→ℝ) :
    ∫ x in z..t,(Iio l).indicator f x = ∫ x in z..l,f x := by
  rw [←intervalIntegral.integral_indicator h]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne l] with x hx _
  by_cases hlt:x<l
  · simp [Set.indicator_of_mem, hlt,hlt.le]
  · have hgt:l<x := lt_of_le_of_ne (le_of_not_gt hlt) hx.symm
    simp [Set.indicator_of_notMem,hlt,not_le_of_gt hgt]

/-- Abel summation on a finite weighted tail, proved by integrating each
step of the tail counting function. -/
theorem abel_tail {ι : Type*} [Fintype ι] (q ell : ι→ℝ)
    (z t : ℝ) (hzt:z≤t) (ht:∀ i,ell i≤t)
    (g g' : ℝ→ℝ) (hg:∀ x∈Icc z t,HasDerivAt g (g' x) x) (hgc:Continuous g') :
    ∑ i∈univ.filter (fun i=>z<ell i),q i*g (ell i) =
      recipTail q ell z*g z + ∫ s in z..t,recipTail q ell s*g' s := by
  classical
  let I := univ.filter (fun i=>z<ell i)
  let f (i:ι) : ℝ→ℝ := (Iio (ell i)).indicator (fun s=>q i*g' s)
  have he (s : ℝ) (hs : s∈Icc z t) : (∑ i∈I,f i s)=recipTail q ell s*g' s := by
    unfold recipTail
    rw [sum_mul]
    have H : univ.filter (fun i=>s<ell i)⊆I := by
      intro i hi
      apply mem_filter.mpr
      exact ⟨mem_univ _,hs.1.trans_lt (mem_filter.mp hi).2⟩
    unfold f
    change (∑ i∈I,if s<ell i then q i*g' s else 0)=_
    rw [←sum_filter]
    have hEq : I.filter (fun i=>s<ell i)=univ.filter (fun i=>s<ell i) := by
      ext i
      simp only [mem_filter]
      constructor
      · intro hi
        exact ⟨mem_univ _,hi.2⟩
      · intro hi
        exact ⟨H (mem_filter.mpr hi),hi.2⟩
    rw [hEq]
  have hint (i : ι) : IntervalIntegrable (f i) volume z t := by
    exact intervalIntegrable_step hzt _ ((hgc.const_mul (q i)).intervalIntegrable z t)
  have hInt : (∫ s in z..t,recipTail q ell s*g' s)=∑ i∈I,∫ s in z..t,f i s := by
    rw [←intervalIntegral.integral_finsetSum (fun i _=>hint i)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hzt]
    intro x hx
    exact (he x hx).symm
  have hOne (i:ι) (hi:i∈I) : (∫ s in z..t,f i s)=q i*(g (ell i)-g z) := by
    have hi' : ell i∈Icc z t := ⟨(mem_filter.mp hi).2.le,ht i⟩
    change (∫ s in z..t,(Iio (ell i)).indicator (fun s=>q i*g' s) s)=_
    rw [integral_Iio_le hi',intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hi'.1]
      intro x hx
      exact hg x ⟨hx.1,hx.2.trans hi'.2⟩
    · exact hgc.intervalIntegrable _ _
  rw [hInt,show recipTail q ell z=∑ i∈I,q i from rfl,sum_mul]
  have Hsum : (∑ i∈I,∫ s in z..t,f i s)=∑ i∈I,q i*(g (ell i)-g z) := sum_congr rfl hOne
  rw [Hsum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

#print axioms abel_tail
theorem recipTail_integrable {ι : Type*} [Fintype ι] (q ell : ι→ℝ)
    {z t : ℝ} (hzt:z≤t) : IntervalIntegrable (recipTail q ell) volume z t := by
  classical
  have H : recipTail q ell = fun s=>∑ i:ι,(Iio (ell i)).indicator (fun _=>q i) s := by
    funext s
    unfold recipTail
    rw [sum_filter]
    rfl
  rw [H]
  have H' : (fun s=>∑ i:ι,(Iio (ell i)).indicator (fun _=>q i) s) =
      ∑ i:ι,(Iio (ell i)).indicator (fun _=>q i) := by ext s; simp
  rw [H']
  exact IntervalIntegrable.sum (univ : Finset ι) (fun i _=>intervalIntegrable_step hzt _
    (continuous_const.intervalIntegrable _ _))

theorem inv_continuousOn_icc {z t : ℝ} (hz:0<z) :
    ContinuousOn (fun s:ℝ=>1/s) (Icc z t) := by
  simp only [one_div]
  exact continuousOn_inv₀.mono (fun x hx=>by
    simp only [mem_compl_iff,mem_singleton_iff]
    exact (hz.trans_le hx.1).ne')

theorem invsq_integral {z t : ℝ} (hz:0<z) (hzt:z≤t) :
    (∫ s in z..t,1/s^2)=1/z-1/t := by
  have hInv := inv_continuousOn_icc (t:=t) hz
  have hCont : ContinuousOn (fun s:ℝ=>1/s^2) (Icc z t) := by
    have H := hInv.pow 2
    change ContinuousOn (fun s : ℝ => (1/s)^2) (Icc z t) at H
    simpa [one_div,inv_pow] using H
  have hEq : (∫ s in z..t,1/s^2)=-(1/t)-(-(1/z)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=z) (b:=t) (f:=fun s:ℝ=> -(1/s)) (f':=fun s=>1/s^2)
    · rw [uIcc_of_le hzt]
      intro x hx
      have hp := hz.trans_le hx.1
      have H := ((hasDerivAt_id x).inv hp.ne').neg
      change HasDerivAt (fun s:ℝ=> -(s⁻¹)) (-(-1/x^2)) x at H
      simpa [one_div,neg_div] using H
    · exact (uIcc_of_le hzt ▸ hCont).intervalIntegrable
  rw [hEq]
  ring

theorem cosine_integral_bound {z t θ : ℝ} (hz:0<z) (hzt:z≤t) (hθ:0<θ)
    (hcut:1≤θ*z) :
    |∫ s in z..t,Real.cos (θ*s)/s|≤2 := by
  have ht := hz.trans_le hzt
  have hu : ContinuousOn (fun s:ℝ=>1/s) (uIcc z t) := by rw [uIcc_of_le hzt];exact inv_continuousOn_icc hz
  have hsq : ContinuousOn (fun s:ℝ=> 1/s^2) (uIcc z t) := by
    have H := hu.pow 2
    change ContinuousOn (fun s : ℝ => (1/s)^2) (uIcc z t) at H
    simpa [one_div,inv_pow] using H
  have hu' : ContinuousOn (fun s:ℝ=> -(1/s^2)) (uIcc z t) := by
    exact hsq.neg
  have hv : Continuous (fun s:ℝ=>Real.sin (θ*s)/θ) := by fun_prop
  have hv' : Continuous (fun s:ℝ=>Real.cos (θ*s)) := by fun_prop
  have hderu (x:ℝ) (hx:x∈Ioo (min z t) (max z t)) :
      HasDerivAt (fun s:ℝ=>1/s) (-(1/x^2)) x := by
    have hx' : 0<x := by rw [min_eq_left hzt,max_eq_right hzt] at hx; exact hz.trans hx.1
    have H := (hasDerivAt_id x).inv hx'.ne'
    change HasDerivAt (fun s:ℝ=>s⁻¹) (-1/x^2) x at H
    simpa [one_div,neg_div] using H
  have hderv (x:ℝ) :
      HasDerivAt (fun s:ℝ=>Real.sin (θ*s)/θ) (Real.cos (θ*x)) x := by
    have H := ((Real.hasDerivAt_sin (θ*x)).comp x ((hasDerivAt_id x).const_mul θ)).div_const θ
    simpa [hθ.ne',mul_div_cancel_right₀] using H
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu
    hv.continuousOn hderu (fun x _=>hderv x) hu'.intervalIntegrable (hv'.intervalIntegrable _ _)
  have he : (∫ s in z..t,Real.cos (θ*s)/s) =
      1/t*(Real.sin (θ*t)/θ) - 1/z*(Real.sin (θ*z)/θ) -
      ∫ s in z..t, -(1/s^2)*(Real.sin (θ*s)/θ) := by
    rw [←hIBP]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hR : |∫ s in z..t, -(1/s^2)*(Real.sin (θ*s)/θ)|≤
      (1/θ)*(1/z-1/t) := by
    let f : ℝ→ℝ := fun s=> -(1/s^2)*(Real.sin (θ*s)/θ)
    have hf : IntervalIntegrable f volume z t :=
      hu'.intervalIntegrable.mul_continuousOn hv.continuousOn
    have hcmp : ContinuousOn (fun s:ℝ=>(1/θ)*(1/s^2)) (uIcc z t) := by
      exact hsq.const_mul _
    apply (intervalIntegral.abs_integral_le_integral_abs hzt).trans
    have H := intervalIntegral.integral_mono_on hzt hf.abs hcmp.intervalIntegrable
      (fun x hx=>by
        dsimp [f]
        have hx0:=hz.trans_le hx.1
        rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤1/x^2),
          abs_div,abs_of_nonneg hθ.le]
        have hS := div_le_div_of_nonneg_right (Real.abs_sin_le_one (θ*x)) hθ.le
        have hM := mul_le_mul_of_nonneg_left hS (by positivity : 0≤1/x^2)
        nlinarith)
    rw [intervalIntegral.integral_const_mul,invsq_integral hz hzt] at H
    exact H
  have hBound (x:ℝ) (hx:0<x) : |1/x*(Real.sin (θ*x)/θ)|≤(1/θ)*(1/x) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/x),abs_div,abs_of_nonneg hθ.le]
    have H := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.abs_sin_le_one (θ*x)) hθ.le)
      (by positivity : 0≤1/x)
    nlinarith
  rw [he]
  let A:=1/t*(Real.sin (θ*t)/θ)
  let B:=1/z*(Real.sin (θ*z)/θ)
  let C:=∫ s in z..t, -(1/s^2)*(Real.sin (θ*s)/θ)
  change |A-B-C|≤2
  have H := (abs_sub (A-B) C).trans (add_le_add (abs_sub A B) hR)
  have H' := H.trans (add_le_add (add_le_add (hBound t ht) (hBound z hz)) (le_refl _))
  have H2 : (1/θ)*(1/z)≤1 := by
    rw [div_mul_div_comm,one_mul]
    exact (div_le_one (mul_pos hθ hz)).mpr hcut
  nlinarith

#print axioms cosine_integral_bound

end
end Occupancy

