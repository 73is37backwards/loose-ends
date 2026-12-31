module
public import problems.erdos_sarkozy_divisor_constant.lean.WeightedFinite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

/-- Finite partial summation for a weighted empirical distribution. -/
theorem weighted_finite_variation {ι} (P:Finset ι) (u w:ι→ℝ) {v L C:ℝ}
    (hv:0≤v) (hu:∀ p∈P,0≤u p ∧ u p≤v)
    (_hC:0≤C)
    (hTail:∀ t∈Set.Icc 0 v, |tailWeight P u w t-L*(v-t)|≤C)
    {f f':ℝ→ℝ} (hf:∀ t,HasDerivAt f (f' t) t) (hfc:Continuous f') :
    |(∑ p∈P,w p*f (u p)) - L*(∫ t in 0..v,f t)| ≤ C*(|f 0|+∫ t in 0..v,|f' t|) := by
  classical
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t=>(hf t).continuousAt
  let ψ := fun p t => (Set.Iic (u p)).indicator (fun s => w p*f' s) t
  have hψ (p:ι) : IntervalIntegrable (ψ p) volume 0 v := by
    have hi : IntervalIntegrable (fun t => w p*f' t) volume 0 v :=
      (continuous_const.mul hfc).intervalIntegrable _ _
    exact ⟨hi.1.indicator measurableSet_Iic,hi.2.indicator measurableSet_Iic⟩
  have hintψ (p:ι) (hp:p∈P) :
      ∫ t in 0..v, ψ p t = w p*(f (u p)-f 0) := by
    change ∫ t in 0..v,({x:ℝ | x ≤ u p}).indicator (fun s=>w p*f' s) t = _
    rw [intervalIntegral.integral_indicator (hu p hp),intervalIntegral.integral_const_mul]
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hfc.intervalIntegrable _ _)]
  have hsum : ∑ p∈P,w p*f (u p) =
      (∑ p∈P,w p)*f 0 + ∫ t in 0..v,∑ p∈P,ψ p t := by
    rw [integral_finsetSum (fun p _=>hψ p),sum_congr rfl fun p hp=>hintψ p hp,Finset.sum_mul,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    ring
  have htail0 : tailWeight P u w 0 = ∑ p∈P,w p := by
    unfold tailWeight
    apply sum_congr rfl
    intro p hp
    exact Set.indicator_of_mem (hu p hp).1 _
  have hmass : |(∑ p∈P,w p)-L*v|≤C := by
    simpa [htail0] using hTail 0 ⟨le_rfl,hv⟩
  let χ := fun t => L*((v-t)*f' t)
  have hcχ : Continuous χ := by fun_prop
  have hχ : (∫ t in 0..v,χ t) = L*((∫ t in 0..v,f t)-v*f 0) := by
    have hder (t:ℝ) : HasDerivAt (fun s=>(v-s)*f s) ((v-t)*f' t-f t) t := by
      convert (((hasDerivAt_const t v).sub (hasDerivAt_id t)).mul (hf t)) using 1
      · rfl
      · simp only [id_eq, Pi.sub_apply]
        ring
    have hcont : Continuous (fun t=>(v-t)*f' t) := by fun_prop
    have hftc := integral_eq_sub_of_hasDerivAt (fun t _=>hder t)
      ((hcont.sub hc).intervalIntegrable 0 v)
    rw [integral_sub (hcont.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at hftc
    dsimp [χ]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp at hftc
    linarith
  have hψsum : IntervalIntegrable (fun t=>∑ p∈P,ψ p t) volume 0 v := by
    have he : (fun t=>∑ p∈P,ψ p t) = ∑ p∈P,ψ p := by
      funext t
      simp only [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum P (fun p _=>hψ p)
  have hpoint (t:ℝ) (ht:t∈Set.Icc 0 v) :
      |(∑ p∈P,ψ p t)-χ t|≤C*|f' t| := by
    have heq : ∑ p∈P,ψ p t = f' t*tailWeight P u w t := by
      unfold tailWeight
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp [ψ]
      by_cases h:t≤u p
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
        ring
      · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]
        ring
    rw [heq]
    change |f' t*tailWeight P u w t - L*((v-t)*f' t)|≤C*|f' t|
    rw [show f' t*tailWeight P u w t-L*((v-t)*f' t)=
      (tailWeight P u w t-L*(v-t))*f' t by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (hTail t ht) (abs_nonneg _)
  have herror : |(∫ t in 0..v,∑ p∈P,ψ p t) - ∫ t in 0..v,χ t|≤C*(∫ t in 0..v,|f' t|) := by
    rw [←integral_sub hψsum (hcχ.intervalIntegrable _ _)]
    have hcont : Continuous (fun t=>C*|f' t|) := continuous_const.mul hfc.abs
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hv
      (f:=fun t=>(∑ p∈P,ψ p t)-χ t) (g:=fun t=>C*|f' t|)
      (Eventually.of_forall (fun t ht=>by
        rw [Real.norm_eq_abs]
        exact hpoint t ⟨ht.1.le,ht.2⟩)) (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm
    simpa [Real.norm_eq_abs] using hnorm
  rw [hsum]
  rw [hχ] at herror
  have heq : (∑ p∈P,w p)*f 0 + (∫ t in 0..v,∑ p∈P,ψ p t) -
    L*(∫ t in 0..v,f t) = ((∑ p∈P,w p)-L*v)*f 0 +
      ((∫ t in 0..v,∑ p∈P,ψ p t) - L*((∫ t in 0..v,f t)-v*f 0)) := by ring
  rw [heq]
  calc
    _ ≤ |((∑ p∈P,w p)-L*v)*f 0| +
      |(∫ t in 0..v,∑ p∈P,ψ p t) - L*((∫ t in 0..v,f t)-v*f 0)| := abs_add_le _ _
    _ ≤ C*|f 0|+C*(∫ t in 0..v,|f' t|) := add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hmass (abs_nonneg _)) herror
    _ = _ := by ring
#print axioms weighted_finite_variation
/-- For decreasing nonnegative profiles bounded by one, the error is
uniform in the length of the interval. -/
theorem weighted_finite_decreasing {ι} (P:Finset ι) (u w:ι→ℝ) {v L C:ℝ}
    (hv:0≤v) (hu:∀ p∈P,0≤u p ∧ u p≤v) (hC:0≤C)
    (hTail:∀ t∈Set.Icc 0 v, |tailWeight P u w t-L*(v-t)|≤C)
    {f f':ℝ→ℝ} (hf:∀ t,HasDerivAt f (f' t) t) (hfc:Continuous f')
    (hdec:∀ t∈Set.Icc 0 v,f' t≤0) (h0:0≤f 0) (h01:f 0≤1) (hv0:0≤f v) :
    |(∑ p∈P,w p*f (u p)) - L*(∫ t in 0..v,f t)| ≤ 2*C := by
  have hvar : (∫ t in 0..v,|f' t|) = f 0-f v := by
    calc
      _ = ∫ t in 0..v,-f' t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hv] at ht
        exact abs_of_nonpos (hdec t ht)
      _=f 0-f v := by
        rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _=>hf t) (hfc.intervalIntegrable _ _)]
        ring
  have h := weighted_finite_variation P u w hv hu hC hTail hf hfc
  rw [hvar,abs_of_nonneg h0] at h
  exact h.trans (by nlinarith [mul_nonneg hC hv0, mul_nonneg hC (sub_nonneg.mpr h01)])
#print axioms weighted_finite_decreasing
end ErdosSarkozySharp
