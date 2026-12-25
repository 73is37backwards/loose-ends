module

public import problems.fu_li_reverse_rogozin.lean.ListAssembly

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory Real
open scoped ENNReal MeasureTheory

def scaleLaw (μ:Measure ℝ) (c:ℝ) : Measure ℝ := μ.map (fun x=>c*x)
def scaleFun (f:ℝ→ℝ) (c x:ℝ) : ℝ := f (x/c)/|c|

theorem scaleLaw_prob (μ:Measure ℝ) [IsProbabilityMeasure μ] (c:ℝ) : IsProbabilityMeasure (scaleLaw μ c) := by
  constructor
  rw [scaleLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

theorem scaleLaw_zero (μ:Measure ℝ) [IsProbabilityMeasure μ] : scaleLaw μ 0=Measure.dirac 0 := by
  simp [scaleLaw,Measure.map_const]

theorem scaleLaw_conv (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c:ℝ) :
    scaleLaw (μ∗ν) c=scaleLaw μ c∗scaleLaw ν c := by
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  exact Measure.map_conv_continuousLinearMap (μ:=μ) (ν:=ν) L

theorem scaleLaw_comp (μ:Measure ℝ) (a b:ℝ) : scaleLaw (scaleLaw μ a) b=scaleLaw μ (b*a) := by
  unfold scaleLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp [mul_assoc]

theorem scaleFun_nonneg {f:ℝ→ℝ} (hn:∀x,0≤f x) (c x:ℝ) : 0≤scaleFun f c x := div_nonneg (hn _) (abs_nonneg _)

theorem scaleFun_measurable {f:ℝ→ℝ} (hf:Measurable f) (c:ℝ) : Measurable (scaleFun f c) :=
  (hf.comp (measurable_id.div_const c)).div_const _

theorem scaleFun_integral (d:ModeDensity) {c:ℝ} (hc:c≠0) : ∫x,scaleFun d.f c x=1 := by
  unfold scaleFun
  rw [integral_div,integral_comp_div,d.normalized,smul_eq_mul,mul_one,div_self (abs_ne_zero.mpr hc)]

theorem scaleFun_integrable (d:ModeDensity) {c:ℝ} (hc:c≠0) : Integrable (scaleFun d.f c) :=
  Integrable.of_integral_ne_zero (scaleFun_integral d hc ▸ one_ne_zero)

theorem scaleFun_lc (d:ModeDensity) {c:ℝ} (hc:c≠0) : LogConcave (scaleFun d.f c) := by
  intro x y r hr0 hr1
  have ha : 0 < |c| := abs_pos.mpr hc
  unfold scaleFun
  rw [Real.div_rpow (d.nonneg _) ha.le,Real.div_rpow (d.nonneg _) ha.le,div_mul_div_comm,
    ← Real.rpow_add ha,show 1-r+r=1 by ring,Real.rpow_one]
  apply div_le_div_of_nonneg_right _ ha.le
  have H := d.lc (x/c) (y/c) r hr0 hr1
  convert H using 1
  congr 1; ring

def ModeDensity.scale (d:ModeDensity) (c:ℝ) (hc:c≠0) : ModeDensity where
  f := scaleFun d.f c
  integrable := scaleFun_integrable d hc
  measurable := scaleFun_measurable d.measurable c
  nonneg := scaleFun_nonneg d.nonneg c
  normalized := scaleFun_integral d hc
  lc := scaleFun_lc d hc
  m := c*d.m
  mode := by
    intro x
    unfold scaleFun
    rw [show (c*d.m)/c=d.m by field_simp [hc]]
    exact div_le_div_of_nonneg_right (d.mode _) (abs_nonneg c)

theorem scaleLaw_density (d:ModeDensity) {c:ℝ} (hc:c≠0) :
    scaleLaw (densityMeasure d.f) c=densityMeasure (scaleFun d.f c) := by
  have := d.prob
  have := scaleLaw_prob (densityMeasure d.f) c
  have : IsProbabilityMeasure (densityMeasure (scaleFun d.f c)) := (d.scale c hc).prob
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  unfold scaleLaw densityMeasure
  rw [integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>c*x) _) (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>f x) _)]
  rw [integral_withDensity_eq_integral_toReal_smul (d.measurable.ennreal_ofReal)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul ((scaleFun_measurable d.measurable c).ennreal_ofReal)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (d.nonneg _),ENNReal.toReal_ofReal (scaleFun_nonneg d.nonneg c _),smul_eq_mul]
  let g :ℝ→ℝ:=fun x=>d.f x*f (c*x)
  have he : ∫ x, scaleFun d.f c x*f x = (∫ x,g (x/c))/|c| := by
    rw [←integral_div]
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    simp [g,scaleFun,mul_div_assoc,show c*(x/c)=x by field_simp [hc]]; ring
  rw [he,integral_comp_div,smul_eq_mul,mul_div_cancel_left₀ _ (abs_ne_zero.mpr hc)]

theorem lc_product_split (d:ModeDensity) (w r:ℝ) (hr:0≤r) (_hr1:r≤1) :
    d.M*d.f ((1+r)*w-r*d.m) ≤ d.f ((1-r)*d.m+r*w)*d.f w := by
  rcases le_total d.m w with h|h
  · have H := logConcave_product d.nonneg d.lc (l:=d.m) (u:=w)
      (v:=(1-r)*d.m+r*w) (r:=(1+r)*w-r*d.m) h
      (by nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]) (by ring)
    simpa [ModeDensity.M,mul_comm] using H
  · have H := logConcave_product d.nonneg d.lc (l:=(1+r)*w-r*d.m) (u:=w)
      (v:=(1-r)*d.m+r*w) (r:=d.m)
      (by nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]) h (by ring)
    simpa [ModeDensity.M,mul_comm] using H

theorem lc_split_integral (d:ModeDensity) {r:ℝ} (hr:0≤r) (hr1:r≤1) :
    d.M/(1+r) ≤ ∫ w,d.f ((1-r)*d.m+r*w)*d.f w := by
  have h1 : 0<1+r := by linarith
  let f : ℝ→ℝ:=fun w=>d.f ((1+r)*w-r*d.m)
  have hfE : ∫ w,f w = (1+r)⁻¹ := by
    let h : ℝ→ℝ:=fun w=>d.f (w-r*d.m)
    change (∫ w,h ((1+r)*w))=_
    rw [integral_comp_mul_left,abs_of_pos (inv_pos.mpr h1),smul_eq_mul]
    have H : ∫ w,h w=1 := by
      unfold h
      rw [show (fun w:ℝ=>d.f (w-r*d.m))=(fun w=>d.f (w+(-r*d.m))) from by funext w; ring_nf]
      rw [integral_add_right_eq_self,d.normalized]
    rw [H,mul_one]
  have hi : Integrable f volume := Integrable.of_integral_ne_zero (by rw [hfE]; positivity)
  have hj : Integrable (fun w=>d.f ((1-r)*d.m+r*w)*d.f w) volume := by
    apply ((d.integrable).const_mul d.M).mono' ((d.measurable.comp (by fun_prop)).mul d.measurable).aestronglyMeasurable (ae_of_all _ fun w=> ?_)
    change ‖d.f ((1-r)*d.m+r*w)*d.f w‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (d.nonneg _) (d.nonneg _))]
    exact mul_le_mul_of_nonneg_right (d.mode _) (d.nonneg _)
  have H := integral_mono (hi.const_mul d.M) hj (fun w=>lc_product_split d w r hr hr1)
  rw [integral_const_mul,hfE] at H
  simpa only [div_eq_mul_inv] using H

theorem lc_split_kernel_bound (d:ModeDensity) {a b:ℝ} (ha:0<a) (hb:0≤b) (hab:b≤a) :
    d.M/(a+b) ≤ kernel (scaleFun d.f a) (scaleLaw (densityMeasure d.f) (-b)) ((a-b)*d.m) := by
  have hL : kernel (scaleFun d.f a) (scaleLaw (densityMeasure d.f) (-b)) ((a-b)*d.m) =
      (∫ w,d.f ((1-b/a)*d.m+(b/a)*w)*d.f w)/a := by
    unfold kernel scaleLaw densityMeasure
    rw [integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>(-b)*x) _) (by
      exact ((scaleFun_measurable d.measurable a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
    rw [integral_withDensity_eq_integral_toReal_smul d.measurable.ennreal_ofReal
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),←integral_div]
    apply integral_congr_ae (ae_of_all _ fun w=> ?_)
    rw [ENNReal.toReal_ofReal (d.nonneg w),smul_eq_mul,scaleFun,abs_of_pos ha]
    rw [show ((a-b)*d.m-(-b)*w)/a=(1-b/a)*d.m+(b/a)*w by field_simp [ha.ne']; ring]
    ring
  rw [hL]
  have H := lc_split_integral d (div_nonneg hb ha.le) ((div_le_one ha).mpr hab)
  have he : d.M/(a+b)=(d.M/(1+b/a))/a := by field_simp [ha.ne',show a+b≠0 by positivity]
  rw [he]
  exact div_le_div_of_nonneg_right H ha.le

theorem scaleFun_neg (f:ℝ→ℝ) (c x:ℝ) : scaleFun f (-c) x=scaleFun f c (-x) := by simp [scaleFun,div_neg,neg_div]

theorem scaleLaw_reflect (μ:Measure ℝ) (c:ℝ) : scaleLaw μ (-c)=(scaleLaw μ c).map (fun x=> -x) := by
  unfold scaleLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp

theorem lc_kernel_reflect (d:ModeDensity) (a b x:ℝ) :
    kernel (scaleFun d.f (-b)) (scaleLaw (densityMeasure d.f) a) x =
       kernel (scaleFun d.f b) (scaleLaw (densityMeasure d.f) (-a)) (-x) := by
  unfold kernel
  rw [scaleLaw_reflect,integral_map (by fun_prop) (by
    exact ((scaleFun_measurable d.measurable b).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
  apply integral_congr_ae (ae_of_all _ fun y=>?_)
  rw [scaleFun_neg]
  congr 1; ring

theorem scaled_kernel_bound_from_law (hc:ClosureHyp) (hd:DominationHyp)
    (d:ModeDensity) {a b:ℝ} (ha:a≠0) {C:ℝ} (hC:0≤C)
    (hbound : scaleLaw (densityMeasure d.f) b ∗ scaleLaw (densityMeasure d.f) a ≤ ENNReal.ofReal C • volume) :
    ∀ x,kernel (scaleFun d.f a) (scaleLaw (densityMeasure d.f) b) x≤C := by
  have := d.prob
  have := scaleLaw_prob (densityMeasure d.f) a
  have := scaleLaw_prob (densityMeasure d.f) b
  by_cases hb:b=0
  · subst b
    rw [scaleLaw_zero,dirac_zero_conv,scaleLaw_density d ha] at hbound
    have H := hd (d.scale a ha) C hC hbound
    intro x
    rw [scaleLaw_zero,kernel,integral_dirac,sub_zero]
    exact H x
  · obtain ⟨w,hw⟩:=hc (d.scale a ha) (d.scale b hb)
    have hW : densityMeasure w.f=scaleLaw (densityMeasure d.f) b∗scaleLaw (densityMeasure d.f) a := by
      rw [hw,← mode_convolution_density]
      change densityMeasure (scaleFun d.f b)∗densityMeasure (scaleFun d.f a)=_
      rw [← scaleLaw_density d hb,← scaleLaw_density d ha]
    have H := hd w C hC (hW ▸ hbound)
    intro x
    rw [hw] at H
    have H' := H x
    change kernel (scaleFun d.f a) (densityMeasure (scaleFun d.f b)) x≤C at H'
    rwa [← scaleLaw_density d hb] at H'

theorem lc_split_peak_from_law (hc:ClosureHyp) (hd:DominationHyp)
    (d:ModeDensity) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b)
    {C:ℝ} (hC:0≤C)
    (hbound : scaleLaw (densityMeasure d.f) a ∗ scaleLaw (densityMeasure d.f) (-b) ≤ ENNReal.ofReal C • volume) :
    d.M/(a+b)≤C := by
  have := d.prob
  have := scaleLaw_prob (densityMeasure d.f) a
  have := scaleLaw_prob (densityMeasure d.f) (-b)
  by_cases h : b≤a
  · have ha' : 0<a := by linarith
    rw [conv_comm] at hbound
    exact (lc_split_kernel_bound d ha' hb h).trans (scaled_kernel_bound_from_law hc hd d ha'.ne' hC hbound _)
  · have hb' : 0<b := by linarith [lt_of_not_ge h]
    have H := scaled_kernel_bound_from_law hc hd d (neg_ne_zero.mpr hb'.ne') hC hbound ((a-b)*d.m)
    rw [lc_kernel_reflect,show -((a-b)*d.m)=(b-a)*d.m by ring] at H
    rw [add_comm]
    exact (lc_split_kernel_bound d hb' ha (le_of_not_ge h)).trans H

end ReverseRogozin
#print axioms ReverseRogozin.lc_split_peak_from_law
