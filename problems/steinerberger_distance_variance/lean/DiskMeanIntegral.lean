module

public import problems.steinerberger_distance_variance.lean.DiskRadial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

noncomputable section
open MeasureTheory Set Real Metric Function
namespace DistanceVariance.DiskSlice
lemma w_cont : Continuous w := by unfold w; fun_prop
private lemma w_zero {x:ℝ} (h : x ∉ Icc (-1:ℝ) 1) : w x=0 := by
  apply Real.sqrt_eq_zero_of_nonpos; by_contra! hlt
  have H : x^2 < 1^2 := by linarith
  exact h ((abs_le.mp (by simpa using (sq_lt_sq.mp H).le)))
lemma disk_abs_real (F:ℝ→ℝ) (hf:Continuous F) :
    (∫ x in B, F |x.re|)=4*∫ s in (0:ℝ)..1, w s * F s := by
  rw [real_slice (fun z=>F |z|) (hf.comp continuous_abs)]
  let f:=fun s:ℝ=>w s*F |s|
  have hc : Continuous f := w_cont.mul (hf.comp continuous_abs)
  have he (z:ℝ) : 2*w z*F |z|=2*f z := by dsimp [f]; ring
  simp_rw [he]; rw [integral_const_mul]
  have hi : (∫ z:ℝ,f z)=∫ z in Icc (-1:ℝ) 1, f z := by
    rw [←integral_indicator measurableSet_Icc]; apply integral_congr_ae; filter_upwards with z
    by_cases hz : z∈Icc (-1:ℝ) 1
    · simp [hz]
    · simp [hz,f,w_zero hz]
  rw [hi,setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=-1) (b:=1)).symm,←intervalIntegral.integral_of_le (by norm_num)]
  have heven (z:ℝ) : f (-z)=f z := by simp [f,w]
  have hsym : (∫ z in (-1:ℝ)..0, f z)=∫ z in 0..1, f z := by
    have H:=intervalIntegral.integral_comp_neg (fun x:ℝ=>f x) (a:=0) (b:=1); simpa only [heven,neg_zero] using H.symm
  have pos : (∫ z in (0:ℝ)..1,f z)=∫ z in (0:ℝ)..1,w z*F z := by
    apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le zero_le_one] at hx; simp [f,abs_of_nonneg hx.1]
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),hsym,pos]; ring

/-- Exact tail antiderivative of x√(1−x²), the only nonpolynomial integral in the mean distance. -/
theorem first_tail (x:ℝ) (hx : x∈Icc (0:ℝ) 1) :
    (∫ t in x..1, t*w t)=(w x)^3/3 := by
  let F:=fun t:ℝ=> -((1-t^2)^((3:ℝ)/2))/3
  have hf : Continuous F:=by dsimp [F]; fun_prop (disch:=norm_num)
  have hd : ∀ t∈Ioo x 1, HasDerivAt F (t*w t) t := by
    intro t ht
    have hh : 0 < 1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [hx.1,ht.1])]
    have der := (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).rpow_const (p:=(3:ℝ)/2) (Or.inl hh.ne')).neg.div_const 3
    convert der using 1
    dsimp; rw [show (3:ℝ)/2-1=1/2 by norm_num,←Real.sqrt_eq_rpow]
    simp [w]; ring
  have integ : IntervalIntegrable (fun t:ℝ=>t*w t) volume x 1 := (continuous_id.mul w_cont).intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hf.continuousOn hd integ
  have hh : 0≤1-x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
  have pe : (1-x^2)^((3:ℝ)/2)=(w x)^3 := by
    rw [show (3:ℝ)/2=(1/2:ℝ)*(3:ℕ) by norm_num,Real.rpow_mul_natCast hh,←Real.sqrt_eq_rpow]; rfl
  rw [H]; simp [F,pe]; ring

private def intervalLaw : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsFiniteMeasure intervalLaw := ⟨by simp [intervalLaw]⟩
private instance : NullSingletonClass intervalLaw := by unfold intervalLaw; infer_instance
private def triangle (p:ℝ×ℝ) : ℝ := if p.1≤p.2 then w p.1*(p.2*w p.2) else 0
private lemma triangle_i : Integrable triangle (intervalLaw.prod intervalLaw) := by
  have h1 : Integrable w intervalLaw := (w_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h2 : Integrable (fun x:ℝ=>x*w x) intervalLaw:= ((continuous_id.mul w_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact (h1.mul_prod h2).indicator (measurableSet_le measurable_fst measurable_snd)
private lemma triangle_eval : (∫ p, triangle p ∂intervalLaw.prod intervalLaw) = 8/45 := by
  rw [integral_prod _ triangle_i]
  have row : ∀ᵐ x ∂intervalLaw, (∫ y,triangle (x,y) ∂intervalLaw) = w x*(w x)^3/3 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with x hx
    have hpt : (fun y:ℝ=>triangle (x,y)) = (Ici x).indicator (fun y=>w x*(y*w y)) := by ext y; by_cases h : x≤y <;> simp [triangle,indicator,h]
    have eq : Ici x ∩ Ioc 0 1 = Icc x 1 := by ext y; exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=> ⟨h.1,lt_of_lt_of_le hx.1 h.1,h.2⟩⟩
    rw [hpt,integral_indicator measurableSet_Ici,intervalLaw,Measure.restrict_restrict measurableSet_Ici,eq,integral_const_mul,setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=x) (b:=1)).symm,←intervalIntegral.integral_of_le hx.2,first_tail x ⟨hx.1.le,hx.2⟩]; ring
  rw [integral_congr_ae row]
  have poly : ∀ᵐ x ∂intervalLaw, w x*(w x)^3/3 = (1-2*x^2+x^4)/3 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with x hx
    have h : (w x)^2=1-x^2 := Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])])
    nlinarith only [congrArg (fun z:ℝ=>z*z) h]
  rw [integral_congr_ae poly,intervalLaw,←intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add ((by fun_prop : Continuous (fun x:ℝ=>1-2*x^2)).intervalIntegrable _ _) ((by fun_prop : Continuous (fun x:ℝ=>x^4)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((by fun_prop : Continuous (fun x:ℝ=>2*x^2)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  norm_num [integral_pow,intervalIntegral.integral_const]

private lemma quadrant_i : Integrable (fun p:ℝ×ℝ=>w p.1*(w p.2*max p.1 p.2)) (intervalLaw.prod intervalLaw) := by
  let f:=fun p:ℝ×ℝ=>w p.1*(w p.2*max p.1 p.2)
  have hc : Continuous f:= (w_cont.comp continuous_fst).mul ((w_cont.comp continuous_snd).mul (continuous_fst.max continuous_snd))
  have hi := hc.continuousOn.integrableOn_compact ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))) (μ:=volume.prod volume)
  unfold intervalLaw; rw [Measure.prod_restrict]; exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem weighted_max : (∫ x in (0:ℝ)..1, w x*(∫ y in (0:ℝ)..1, w y*max x y))=16/45 := by
  let f:=fun p:ℝ×ℝ=>w p.1*(w p.2*max p.1 p.2)
  have hpt : ∀ᵐ p ∂intervalLaw.prod intervalLaw, f p=triangle p + triangle p.swap := by
    have Hne : ∀ᵐ p:ℝ×ℝ ∂intervalLaw.prod intervalLaw, p.2≠p.1 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · exact ae_of_all _ fun x=>intervalLaw.ae_ne x
      · exact (measurableSet_eq_fun measurable_snd measurable_fst).compl
    filter_upwards [Hne] with ⟨x,y⟩ hn
    change y≠x at hn
    rcases lt_or_gt_of_ne hn with h|h
    · simp only [f,triangle,Prod.swap_prod_mk,not_le_of_gt h,h.le,ite_false,ite_true,max_eq_left h.le,zero_add]; ring
    · simp only [f,triangle,Prod.swap_prod_mk,not_le_of_gt h,h.le,ite_false,ite_true,max_eq_right h.le,add_zero]; ring
  have H : (∫ p, f p ∂intervalLaw.prod intervalLaw) = 16/45 := by
    rw [integral_congr_ae hpt,integral_add (f:=triangle) (g:=fun p=>triangle p.swap) triangle_i triangle_i.swap,integral_prod_swap,triangle_eval]; norm_num
  rw [integral_prod f quadrant_i] at H
  have e (x:ℝ) : (∫ y,f (x,y) ∂intervalLaw) = w x*(∫ y,w y*max x y ∂intervalLaw) := by exact integral_const_mul (w x) (fun y:ℝ=>w y*max x y)
  simp_rw [e] at H
  simpa only [intervalIntegral.integral_of_le zero_le_one,intervalLaw] using H

private instance : IsFiniteMeasure ((volume:Measure ℂ).restrict B) := ⟨by simp [B]⟩
private lemma Bint {F:ℂ→ℝ} (h:Continuous F): IntegrableOn F B := (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
private lemma Bsymm (F:ℂ→ℝ) : (∫ x in B, F (-x))=∫ x in B,F x := by
  have h := (Measure.measurePreserving_neg (volume:Measure ℂ)).setIntegral_preimage_emb (Homeomorph.neg ℂ).measurableEmbedding F B
  have e : (fun x:ℂ=>-x) ⁻¹' B=B := by ext x; simp [B,mem_ball]
  rw [e] at h; exact h
private lemma symm_abs (a x:ℝ) : (|a-x|+|a+x|)/2 = max |a| |x| := by
  cases le_total 0 a with
  | inl ha => rcases le_total 0 x with hx|hx
              · rw [abs_of_nonneg ha,abs_of_nonneg hx,abs_of_nonneg (add_nonneg ha hx)]
                rcases le_total a x with h|h
                · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
                · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
              · rw [abs_of_nonneg ha,abs_of_nonpos hx,abs_of_nonneg (sub_nonneg.mpr (hx.trans ha))]
                rcases le_total a (-x) with h|h
                · rw [max_eq_right h,abs_of_nonpos (by linarith : a+x≤0)]; ring
                · rw [max_eq_left h,abs_of_nonneg (by linarith : 0≤a+x)]; ring
  | inr ha => rcases le_total 0 x with hx|hx
              · rw [abs_of_nonpos ha,abs_of_nonneg hx,abs_of_nonpos (sub_nonpos.mpr (ha.trans hx))]
                rcases le_total (-a) x with h|h
                · rw [max_eq_right h,abs_of_nonneg (by linarith : 0≤a+x)]; ring
                · rw [max_eq_left h,abs_of_nonpos (by linarith : a+x≤0)]; ring
              · rw [abs_of_nonpos ha,abs_of_nonpos hx,abs_of_nonpos (add_nonpos ha hx)]
                rcases le_total a x with h|h
                · rw [max_eq_left (neg_le_neg h),abs_of_nonpos (sub_nonpos.mpr h)]; ring
                · rw [max_eq_right (neg_le_neg h),abs_of_nonneg (sub_nonneg.mpr h)]; ring
lemma H_max (a:ℝ) : H a=∫ z in B, max |a| |z.re| := by
  have hn := Bsymm (fun z:ℂ=>|a-z.re|); simp only [Complex.neg_re,sub_neg_eq_add] at hn
  have he (z:ℂ):=symm_abs a z.re
  simp_rw [←he,integral_div,integral_add (Bint (F:=fun z:ℂ=>|a-z.re|) (by fun_prop)) (Bint (F:=fun z:ℂ=>|a+z.re|) (by fun_prop)),hn]; unfold H; ring

private def M (a:ℝ) := ∫ z in B,max (min a 1) |z.re|
private lemma M_cts : Continuous M := by
  apply continuous_of_dominated (bound:=fun _=>1)
  · intro; fun_prop
  · intro x; filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet B from measurableSet_ball)] with z hz
    have H : ‖z‖<1 := by simpa [B,mem_ball] using hz
    change ‖max (min x 1) |z.re|‖ ≤ 1
    rw [Real.norm_of_nonneg ((abs_nonneg z.re).trans (le_max_right _ _))]
    exact max_le (min_le_right _ _) ((Complex.abs_re_le_norm _).trans H.le)
  · exact integrable_const _
  · filter_upwards with x; fun_prop

theorem scalar_disk_total : (∫ x in B, H x.re)=256/45 := by
  have Hp : ∀ᵐ z ∂(volume:Measure ℂ).restrict B, H z.re=M |z.re| := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet B from measurableSet_ball)] with z hz
    have hn : ‖z‖<1:=by simpa [B,mem_ball] using hz
    simpa [M,min_eq_left ((Complex.abs_re_le_norm _).trans hn.le)] using H_max z.re
  rw [integral_congr_ae Hp,disk_abs_real M M_cts]
  have hi : (∫ s in (0:ℝ)..1,w s*M s)=4*(∫ s in (0:ℝ)..1,w s*(∫ y in (0:ℝ)..1,w y*max s y)) := by
    rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    have e : M x = 4*∫ y in (0:ℝ)..1,w y*max x y := by simpa [M,min_eq_left hx.2] using disk_abs_real (max x) (continuous_const.max continuous_id)
    dsimp only; rw [e]; ring
  rw [hi,weighted_max]; norm_num

#print axioms first_tail
#print axioms weighted_max
#print axioms scalar_disk_total
end DistanceVariance.DiskSlice
