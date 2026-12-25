module

public import problems.fu_li_reverse_rogozin.lean.EndpointLevel
public import problems.fu_li_reverse_rogozin.lean.ALLogConcave
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

def leftSource (g:ModeDensity) (M s:ℝ) (y:ℝ) : ℝ := Real.exp (y/s)*(g.f y-M)
def rightSource (g:ModeDensity) (M s:ℝ) (y:ℝ) : ℝ := Real.exp (-y/s)*(g.f y-M)
def past (g:ModeDensity) (M s x:ℝ) : ℝ := ∫ y in Iic x, leftSource g M s y
def future (g:ModeDensity) (M s x:ℝ) : ℝ := ∫ y in Ioi x, rightSource g M s y

theorem leftSource_integrable (g:ModeDensity) {M s:ℝ} (hM:0≤M) (hs:0<s) (x:ℝ) : IntegrableOn (leftSource g M s) (Iic x) := by
  have he : IntegrableOn (fun y:ℝ=>Real.exp (y/s)) (Iic x) := by
    simpa [div_eq_mul_inv,mul_comm] using integrableOn_exp_mul_Iic (inv_pos.mpr hs) x
  apply (he.mul_const (g.M+M)).mono'
  · unfold leftSource; exact ((by fun_prop : Measurable (fun y:ℝ=>Real.exp (y/s))).mul (g.measurable.sub_const M)).aestronglyMeasurable
  · apply ae_of_all _
    intro y
    have hb : ‖g.f y-M‖≤g.M+M := (norm_sub_le _ _).trans (add_le_add (g.bound _) (by simp [Real.norm_eq_abs,abs_of_nonneg hM]))
    rw [leftSource,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem rightSource_integrable (g:ModeDensity) {M s:ℝ} (hM:0≤M) (hs:0<s) (x:ℝ) : IntegrableOn (rightSource g M s) (Ioi x) := by
  have he : IntegrableOn (fun y:ℝ=>Real.exp (-y/s)) (Ioi x) := by
    simpa [div_eq_mul_inv,mul_comm,neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hs)) x
  apply (he.mul_const (g.M+M)).mono'
  · unfold rightSource; exact ((by fun_prop : Measurable (fun y:ℝ=>Real.exp (-y/s))).mul (g.measurable.sub_const M)).aestronglyMeasurable
  · apply ae_of_all _
    intro y
    have hb : ‖g.f y-M‖≤g.M+M := (norm_sub_le _ _).trans (add_le_add (g.bound _) (by simp [Real.norm_eq_abs,abs_of_nonneg hM]))
    rw [rightSource,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem past_add (g:ModeDensity) {M s:ℝ} (hM:0≤M) (hs:0<s) {x z:ℝ} (hxz:x≤z) :
    past g M s z=past g M s x+∫ y in Ioc x z,leftSource g M s y := by
  unfold past
  have he : Iic x ∪ Ioc x z=Iic z := by
    ext y; simp only [mem_union,mem_Iic,mem_Ioc]; constructor
    · rintro (hy|⟨hx,hy⟩); exact hy.trans hxz; exact hy
    · intro hy; by_cases h:y≤x; exact Or.inl h; exact Or.inr ⟨lt_of_not_ge h,hy⟩
  -- the set identity uses the order of the endpoints
  rw [← he,setIntegral_union]
  · exact Set.disjoint_left.mpr fun y hy hz=>not_lt_of_ge hy hz.1
  · exact measurableSet_Ioc
  · exact leftSource_integrable g hM hs x
  · exact (leftSource_integrable g hM hs z).mono_set Ioc_subset_Iic_self

theorem future_add (g:ModeDensity) {M s:ℝ} (hM:0≤M) (hs:0<s) {x z:ℝ} (hxz:x≤z) :
    future g M s x=(∫ y in Ioc x z,rightSource g M s y)+future g M s z := by
  unfold future
  have he : Ioc x z ∪ Ioi z=Ioi x := by
    ext y; simp only [mem_union,mem_Ioc,mem_Ioi]; constructor
    · rintro (⟨hx,hy⟩|hy); exact hx; linarith
    · intro hy; by_cases h:y≤z; exact Or.inl ⟨hy,h⟩; exact Or.inr (lt_of_not_ge h)
  rw [← he,setIntegral_union]
  · exact Set.disjoint_left.mpr fun y hy hz=>not_lt_of_ge hy.2 hz
  · exact measurableSet_Ioi
  · exact (rightSource_integrable g hM hs x).mono_set Ioc_subset_Ioi_self
  · exact rightSource_integrable g hM hs z

private theorem ae_ne_point (x:ℝ) (s:Set ℝ) : ∀ᵐ y ∂(volume:Measure ℝ).restrict s,y≠x := by
  apply ae_restrict_of_ae
  rw [ae_iff]; simp

private theorem source_middle_nonnegative (g:ModeDensity) {M s u w x z:ℝ}
    (hpos:∀ y∈Ioo u w,M<g.f y) (hx:u≤x) (hz:z≤w) :
    0≤(∫ y in Ioc x z,leftSource g M s y) ∧ 0≤(∫ y in Ioc x z,rightSource g M s y) := by
  have h : ∀ᵐ y ∂(volume:Measure ℝ).restrict (Ioc x z), 0≤g.f y-M := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc,ae_ne_point w (Ioc x z)] with y hy hn
    exact sub_nonneg.mpr (hpos y ⟨hx.trans_lt hy.1,lt_of_le_of_ne (hy.2.trans hz) hn⟩).le
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [h] with y hy
    exact mul_nonneg (Real.exp_pos _).le hy
  · apply integral_nonneg_of_ae
    filter_upwards [h] with y hy
    exact mul_nonneg (Real.exp_pos _).le hy

/-- If the left-convolution centered kernel is positive anywhere, it is
positive at the right endpoint of the positive level interval. -/
theorem past_positive_at_right (g:ModeDensity) {M s u w x:ℝ} (hM:0≤M) (hs:0<s)
    (_huw:u≤w) (hpos:∀ y∈Ioo u w,M<g.f y) (hl:∀y<u,g.f y≤M) (hr:∀y>w,g.f y≤M)
    (hx:0<past g M s x) : 0<past g M s w := by
  have hxu : u<x := by
    by_contra! h
    have hn : past g M s x≤0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Iic,ae_ne_point u (Iic x)] with y hy hne
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hl y (lt_of_le_of_ne (hy.trans h) hne)))
    linarith
  by_cases hxw:x≤w
  · rw [past_add g hM hs hxw]
    exact add_pos_of_pos_of_nonneg hx (source_middle_nonnegative g hpos hxu.le le_rfl).1
  · have H := past_add g hM hs (le_of_not_ge hxw)
    have hnon : (∫ y in Ioc w x,leftSource g M s y)≤0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with y hy
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hr y hy.1))
    linarith

/-- The symmetric future-kernel positivity transfer. -/
theorem future_positive_at_left (g:ModeDensity) {M s u w x:ℝ} (hM:0≤M) (hs:0<s)
    (_huw:u≤w) (hpos:∀ y∈Ioo u w,M<g.f y) (hl:∀y<u,g.f y≤M) (hr:∀y>w,g.f y≤M)
    (hx:0<future g M s x) : 0<future g M s u := by
  have hxw : x<w := by
    by_contra! h
    have hn : future g M s x≤0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with y hy
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hr y (h.trans_lt hy)))
    linarith
  by_cases hux:u≤x
  · rw [future_add g hM hs hux]
    exact add_pos_of_nonneg_of_pos (source_middle_nonnegative g hpos le_rfl hxw.le).2 hx
  · have H := future_add g hM hs (le_of_not_ge hux)
    have hnon : (∫ y in Ioc x u,rightSource g M s y)≤0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc,ae_ne_point u (Ioc x u)] with y hy hne
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hl y (lt_of_le_of_ne hy.2 hne)))
    linarith

/-- Affine substitution with negative slope, stated for an arbitrary real
integrand so that no separate change of variables premise is left. -/
theorem integral_left_affine (f:ℝ→ℝ) (u:ℝ) {s:ℝ} (hs:0<s) :
    (∫ y in Iic u,f y)=s*(∫ t in Ici (0:ℝ), f (u-s*t)) := by
  let H := (Iic u).indicator f
  have he : (Ici (0:ℝ)).indicator (fun t=>f (u-s*t)) = (fun t=>H (u+(-s)*t)) := by
    funext t
    by_cases ht:0≤t
    · have h : u+(-s)*t∈Iic u := by change u+(-s)*t≤u; nlinarith [mul_nonneg hs.le ht]
      simp only [H]; rw [indicator_of_mem ht,indicator_of_mem h]; congr 1; ring
    · have h : u+(-s)*t∉Iic u := by change ¬ u+(-s)*t≤u; intro hh; nlinarith [mul_neg_of_pos_of_neg hs (lt_of_not_ge ht)]
      simp only [H]; rw [indicator_of_notMem ht,indicator_of_notMem h]
  rw [←integral_indicator measurableSet_Iic,←integral_indicator measurableSet_Ici,he]
  change (∫ y,H y)=s*(∫ t:ℝ,H (u+(-s)*t))
  rw [integral_comp_mul_left (fun z:ℝ=>H (u+z)) (-s),integral_add_left_eq_self,abs_inv,abs_neg,abs_of_pos hs,smul_eq_mul]
  field_simp

/-- Affine substitution on the right half-line. -/
theorem integral_right_affine (f:ℝ→ℝ) (u:ℝ) {s:ℝ} (hs:0<s) :
    (∫ y in Ioi u,f y)=s*(∫ t in Ici (0:ℝ), f (u+s*t)) := by
  rw [←integral_Ici_eq_integral_Ioi]
  let H := (Ici u).indicator f
  have he : (Ici (0:ℝ)).indicator (fun t=>f (u+s*t)) = (fun t=>H (u+s*t)) := by
    funext t
    by_cases ht:0≤t
    · have h : u+s*t∈Ici u := by change u≤u+s*t; nlinarith [mul_nonneg hs.le ht]
      simp only [H]; rw [indicator_of_mem ht,indicator_of_mem h]
    · have h : u+s*t∉Ici u := by change ¬ u≤u+s*t; intro hh; nlinarith [mul_neg_of_pos_of_neg hs (lt_of_not_ge ht)]
      simp only [H]; rw [indicator_of_notMem ht,indicator_of_notMem h]
  rw [←integral_indicator measurableSet_Ici,←integral_indicator measurableSet_Ici,he]
  change (∫ y,H y)=s*(∫ t:ℝ,H (u+s*t))
  rw [integral_comp_mul_left (fun z:ℝ=>H (u+z)) s,integral_add_left_eq_self,abs_of_pos (inv_pos.mpr hs),smul_eq_mul]
  field_simp

#print axioms past_positive_at_right
#print axioms future_positive_at_left
#print axioms integral_left_affine
#print axioms integral_right_affine
/-- Scale-normalized tail deficits. The unweighted argument moves outward
as the exponential scale increases. -/
def leftTailNorm (g:ModeDensity) (M u s:ℝ) : ℝ :=
  ∫ t in Ici (0:ℝ), Real.exp (-t)*(M-g.f (u-s*t))
def rightTailNorm (g:ModeDensity) (M w s:ℝ) : ℝ :=
  ∫ t in Ici (0:ℝ), Real.exp (-t)*(M-g.f (w+s*t))

private theorem exp_neg_integrable_Ici : IntegrableOn (fun t:ℝ=>Real.exp (-t)) (Ici 0) := by
  have H := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0
  simp only [neg_one_mul] at H
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr H

private theorem tailNorm_integrable (g:ModeDensity) {M:ℝ} (hM:0≤M) (v:ℝ) (s:ℝ) :
    IntegrableOn (fun t:ℝ=>Real.exp (-t)*(M-g.f (v+s*t))) (Ici 0) := by
  apply (exp_neg_integrable_Ici.mul_const (g.M+M)).mono'
  · exact ((by fun_prop : Measurable (fun t:ℝ=>Real.exp (-t))).mul
      (measurable_const.sub (g.measurable.comp (by fun_prop)))).aestronglyMeasurable
  · apply ae_of_all _
    intro t
    have hb : ‖M-g.f (v+s*t)‖≤g.M+M := (norm_sub_le _ _).trans
      (by rw [Real.norm_eq_abs,abs_of_nonneg hM,add_comm]; exact add_le_add (g.bound _) le_rfl)
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

theorem leftTail_identity (g:ModeDensity) (M u:ℝ) {s:ℝ} (hs:0<s) :
    past g M s u = -s*Real.exp (u/s)*leftTailNorm g M u s := by
  unfold past leftTailNorm
  rw [integral_left_affine _ u hs,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun t=>?_)
  unfold leftSource
  have he : (u-s*t)/s=u/s-t := by field_simp
  rw [he,Real.exp_sub,Real.exp_neg]
  ring

theorem rightTail_identity (g:ModeDensity) (M w:ℝ) {s:ℝ} (hs:0<s) :
    future g M s w = -s*Real.exp (-w/s)*rightTailNorm g M w s := by
  unfold future rightTailNorm
  rw [integral_right_affine _ w hs,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun t=>?_)
  unfold rightSource
  have he : -(w+s*t)/s= -w/s-t := by field_simp; ring
  rw [he,Real.exp_sub,Real.exp_neg]
  ring

theorem leftTailNorm_mono (g:ModeDensity) {M u a s:ℝ} (hM:0≤M) (hu:u≤g.m) (ha:0≤a) (has:a≤s) :
    leftTailNorm g M u a≤leftTailNorm g M u s := by
  unfold leftTailNorm
  have haI : IntegrableOn (fun t:ℝ=>Real.exp (-t)*(M-g.f (u-a*t))) (Ici 0) := by
    simpa only [neg_mul,sub_eq_add_neg] using tailNorm_integrable g hM u (-a)
  have hsI : IntegrableOn (fun t:ℝ=>Real.exp (-t)*(M-g.f (u-s*t))) (Ici 0) := by
    simpa only [neg_mul,sub_eq_add_neg] using tailNorm_integrable g hM u (-s)
  apply integral_mono_ae haI hsI
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ici] with t ht
  have h1 : u-s*t≤u-a*t := by nlinarith [mul_le_mul_of_nonneg_right has ht]
  have h2 : u-a*t≤g.m := by nlinarith [mul_nonneg ha ht]
  have H := g.unimodal_of_lc.1 (mem_Iic.mpr (h1.trans h2)) (mem_Iic.mpr h2) h1
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left H M) (Real.exp_pos _).le

theorem rightTailNorm_mono (g:ModeDensity) {M w a s:ℝ} (hM:0≤M) (hw:g.m≤w) (ha:0≤a) (has:a≤s) :
    rightTailNorm g M w a≤rightTailNorm g M w s := by
  unfold rightTailNorm
  apply integral_mono_ae (tailNorm_integrable g hM w a) (tailNorm_integrable g hM w s)
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ici] with t ht
  have h1 : w+a*t≤w+s*t := by nlinarith [mul_le_mul_of_nonneg_right has ht]
  have h2 : g.m≤w+a*t := by nlinarith [mul_nonneg ha ht]
  have H := g.unimodal_of_lc.2 (mem_Ici.mpr h2) (mem_Ici.mpr (h2.trans h1)) h1
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left H M) (Real.exp_pos _).le

theorem leftTailNorm_nonneg (g:ModeDensity) {M u s:ℝ} (hs:0<s) (hl:∀ y<u,g.f y≤M) :
    0≤leftTailNorm g M u s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ici,ae_ne_point 0 (Ici 0)] with t ht hne
  have htp : 0<t := lt_of_le_of_ne ht (Ne.symm hne)
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hl _ (by nlinarith [mul_pos hs htp])))

theorem rightTailNorm_nonneg (g:ModeDensity) {M w s:ℝ} (hs:0<s) (hr:∀ y>w,g.f y≤M) :
    0≤rightTailNorm g M w s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ici,ae_ne_point 0 (Ici 0)] with t ht hne
  have htp : 0<t := lt_of_le_of_ne ht (Ne.symm hne)
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hr _ (by nlinarith [mul_pos hs htp])))

#print axioms leftTailNorm_mono
#print axioms rightTailNorm_mono
#print axioms leftTail_identity
#print axioms rightTail_identity
end ReverseRogozin.Heterogeneous
