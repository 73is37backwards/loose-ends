module

public import problems.steinerberger_distance_variance.lean.DiskSlice
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set Real Metric Function
open DistanceVariance.PlanarGini
namespace DistanceVariance.DiskSlice

def H (a:ℝ) := ∫ x in B, |a-x.re|
def tent (a x:ℝ) := max (a-|x|) 0
private lemma tent_cts (a:ℝ) : Continuous (tent a) := by unfold tent; fun_prop
private lemma tent_eq (a:ℝ) (_ha:0≤a) : tent a = (Icc (-a) a).indicator (fun x=>a-|x|) := by
  ext x
  by_cases h : x∈Icc (-a) a
  · rw [indicator_of_mem h]; exact max_eq_left (sub_nonneg.mpr (abs_le.mpr h))
  · rw [indicator_of_notMem h]; exact max_eq_right (sub_nonpos.mpr (lt_of_not_ge (fun H=>h (abs_le.mp H))).le)
private lemma tent_int (a:ℝ) (ha:0≤a) : Integrable (tent a) := by
  rw [tent_eq a ha,integrable_indicator_iff measurableSet_Icc]; exact (by fun_prop : Continuous (fun x:ℝ=>a-|x|)).continuousOn.integrableOn_compact isCompact_Icc
private lemma tent_area (a:ℝ) (ha:0≤a) : ∫ x:ℝ, tent a x = a^2 := by
  rw [tent_eq a ha,integral_indicator measurableSet_Icc,setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=-a) (b:=a)).symm,←intervalIntegral.integral_of_le (by linarith : -a≤a)]
  let F:=fun x:ℝ=>a-|x|
  change (∫ x in (-a)..a, F x)=a^2
  have hF : Continuous F:=by dsimp [F]; fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=0) (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  have hneg : (∫ x in (-a)..0, F x)=∫ x in (-a)..0, a+x := by
    apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le (by linarith)] at hx
    simp [F,abs_of_nonpos hx.2]
  have hpos : (∫ x in 0..a, F x)=∫ x in 0..a, a-x := by
    apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le ha] at hx
    simp [F,abs_of_nonneg hx.1]
  rw [hneg,hpos,intervalIntegral.integral_add (f:=fun _:ℝ=>a) (g:=fun x:ℝ=>x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_sub (f:=fun _:ℝ=>a) (g:=fun x:ℝ=>x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  simp [integral_id]; ring
private lemma disk_integrable {F:ℂ→ℝ} (h:Continuous F) : IntegrableOn F B := (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
private lemma disk_symm (F:ℂ→ℝ) : (∫ x in B, F (-x))=∫ x in B,F x := by
  have h := (Measure.measurePreserving_neg (volume:Measure ℂ)).setIntegral_preimage_emb (Homeomorph.neg ℂ).measurableEmbedding F B
  have e : (fun x:ℂ=>-x) ⁻¹' B=B := by ext x; simp [B,mem_ball]
  rw [e] at h; exact h
private lemma abs_split (a x:ℝ) (ha:0≤a) : (|a-x|+|a+x|)/2 = |x|+tent a x := by
  unfold tent
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (add_nonneg ha hx)]
    rcases le_total x a with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonpos hx,abs_of_nonneg (sub_nonneg.mpr (hx.trans ha))]
    rcases le_total 0 (a+x) with h|h
    · rw [abs_of_nonneg h,max_eq_left (by linarith : 0 ≤ a- -x)]; ring
    · rw [abs_of_nonpos h,max_eq_right (by linarith : a- -x ≤ 0)]; ring
private lemma H_tent (a:ℝ) (ha:0≤a) : H a = ∫ z in B, |z.re|+tent a z.re := by
  have Hneg := disk_symm (fun z:ℂ=>|a-z.re|)
  simp only [Complex.neg_re,sub_neg_eq_add] at Hneg
  have i1 := disk_integrable (F:=fun z:ℂ=>|a-z.re|) (by fun_prop)
  have i2 := disk_integrable (F:=fun z:ℂ=>|a+z.re|) (by fun_prop)
  have hpt (z:ℂ) := abs_split a z.re ha
  simp_rw [←hpt,integral_div,integral_add i1 i2,Hneg]; unfold H; ring
private lemma weight_int (a:ℝ) : Integrable (fun x:ℝ=>(2*w x)*tent a x) := by
  have H : Continuous (fun x:ℝ=>(2*w x)*tent a x) := by unfold w tent; fun_prop
  have hi : IntegrableOn (fun x:ℝ=>(2*w x)*tent a x) (Icc (-1:ℝ) 1) volume := H.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx; apply mul_eq_zero_of_left; unfold w; rw [Real.sqrt_eq_zero_of_nonpos]; ring; by_contra! h
  have : x^2 < 1^2 := by linarith
  exact hx (abs_le.mp (by simpa using (sq_lt_sq.mp this).le))
/-- The true disk marginal has scalar potential increments at most twice the squared-radius increment, for unnormalized area. -/
theorem H_increment (a b:ℝ) (hb:0≤b) (hba:b≤a) : H a-H b ≤ 2*(a^2-b^2) := by
  rw [H_tent a (le_trans hb hba),H_tent b hb]
  have z1:=disk_integrable (F:=fun z:ℂ=>|z.re|) (by fun_prop)
  have zt (v:ℝ) : IntegrableOn (fun z:ℂ=>tent v z.re) B volume :=disk_integrable ((tent_cts v).comp Complex.continuous_re)
  rw [integral_add z1 (zt a),integral_add z1 (zt b)]
  simp only [add_sub_add_left_eq_sub]
  rw [real_slice (tent a) (tent_cts a),real_slice (tent b) (tent_cts b),←integral_sub (weight_int a) (weight_int b)]
  have ih := ((tent_int a (hb.trans hba)).sub (tent_int b hb)).const_mul 2
  have hm := integral_mono ((weight_int a).sub (weight_int b)) ih (fun x=>show (2*w x)*tent a x-(2*w x)*tent b x ≤ 2*(tent a x-tent b x) by
    have hw : w x ≤ 1 := (Real.sqrt_le_one.mpr (by nlinarith only [sq_nonneg x]))
    have ht : tent b x ≤ tent a x := max_le_max_right _ (sub_le_sub_right hba _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht)])
  change (∫ x:ℝ, (2*w x)*tent a x-(2*w x)*tent b x) ≤ ∫ x:ℝ, 2*(tent a x-tent b x) at hm
  rw [integral_const_mul,integral_sub (tent_int a (hb.trans hba)) (tent_int b hb),tent_area a (hb.trans hba),tent_area b hb] at hm
  exact hm
end DistanceVariance.DiskSlice
