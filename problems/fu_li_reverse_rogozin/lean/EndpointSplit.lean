module

public import problems.fu_li_reverse_rogozin.lean.EndpointKernel

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

/-- The normalized split estimate, proved separately in WeightedSplit. -/
def WeightedSplitHyp : Prop := ∀ (F:ℝ→ℝ) (D p q:ℝ), 0<D → 0<p → 0<q → p+q=1 →
    Measurable F → IntegrableOn F (Icc 0 D) → (∀ y,0≤F y) → (∀ y∈Ioo 0 D,0<F y) → LogConcave F →
    ∃ x∈Ioo 0 D, (∫ y in Icc 0 x, Real.exp (y/p)/p*F y) ≥ (∫ y in Icc 0 D, Real.exp y*F y) ∧
      (∫ y in Icc x D, Real.exp ((D-y)/q)/q*F y) ≥ (∫ y in Icc 0 D, Real.exp (D-y)*F y)

def leftPrefix (g:ModeDensity) (M a u x:ℝ) : ℝ :=
  ∫ y in Icc u x, Real.exp ((y-u)/a)/a*levelPart g.f M y
def rightPrefix (g:ModeDensity) (M b w x:ℝ) : ℝ :=
  ∫ y in Icc x w, Real.exp ((w-y)/b)/b*levelPart g.f M y

private theorem leftPrefix_source (g:ModeDensity) {M a u w x:ℝ} (ha:0<a) (_hux:u≤x) (hxw:x≤w)
    (hpos:∀ y∈Ioo u w,M<g.f y) :
    a*Real.exp (u/a)*leftPrefix g M a u x = ∫ y in Ioc u x,leftSource g M a y := by
  unfold leftPrefix
  rw [integral_Icc_eq_integral_Ioc,←integral_const_mul]
  apply integral_congr_ae
  have hn : ∀ᵐ y ∂(volume:Measure ℝ).restrict (Ioc u x), y≠w := by apply ae_restrict_of_ae; rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc,hn] with y hy hne
  have hgy := hpos y ⟨hy.1,lt_of_le_of_ne (hy.2.trans hxw) hne⟩
  rw [levelPart,max_eq_left (sub_nonneg.mpr hgy.le),leftSource]
  calc
    _ = (Real.exp (u/a)*Real.exp ((y-u)/a))*(g.f y-M) := by field_simp [ha.ne']
    _ = _ := by rw [←Real.exp_add,show u/a+(y-u)/a=y/a by ring]

private theorem rightPrefix_source (g:ModeDensity) {M b u w x:ℝ} (hb:0<b) (hux:u≤x) (_hxw:x≤w)
    (hpos:∀ y∈Ioo u w,M<g.f y) :
    b*Real.exp (-w/b)*rightPrefix g M b w x = ∫ y in Ioc x w,rightSource g M b y := by
  unfold rightPrefix
  rw [integral_Icc_eq_integral_Ioc,←integral_const_mul]
  apply integral_congr_ae
  have hn : ∀ᵐ y ∂(volume:Measure ℝ).restrict (Ioc x w), y≠w := by apply ae_restrict_of_ae; rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc,hn] with y hy hne
  have hgy := hpos y ⟨hux.trans_lt hy.1,lt_of_le_of_ne hy.2 hne⟩
  rw [levelPart,max_eq_left (sub_nonneg.mpr hgy.le),rightSource]
  calc
    _ = (Real.exp (-w/b)*Real.exp ((w-y)/b))*(g.f y-M) := by field_simp [hb.ne']
    _ = _ := by rw [←Real.exp_add,show -w/b+(w-y)/b= -y/b by ring]

theorem past_prefix_identity (g:ModeDensity) {M a u w x:ℝ} (hM:0≤M) (ha:0<a) (hux:u≤x) (hxw:x≤w)
    (hpos:∀ y∈Ioo u w,M<g.f y) :
    past g M a x=a*Real.exp (u/a)*(leftPrefix g M a u x-leftTailNorm g M u a) := by
  rw [past_add g hM ha hux,leftTail_identity g M u ha,←leftPrefix_source g ha hux hxw hpos]
  ring

theorem future_prefix_identity (g:ModeDensity) {M b u w x:ℝ} (hM:0≤M) (hb:0<b) (hux:u≤x) (hxw:x≤w)
    (hpos:∀ y∈Ioo u w,M<g.f y) :
    future g M b x=b*Real.exp (-w/b)*(rightPrefix g M b w x-rightTailNorm g M w b) := by
  rw [future_add g hM hb hxw,rightTail_identity g M w hb,←rightPrefix_source g hb hux hxw hpos]
  ring

/-- Ordinary finite affine substitution, with Lebesgue endpoint convention
 explicitly preserved. -/
theorem integral_Icc_affine (f:ℝ→ℝ) (u:ℝ) {a b s:ℝ} (hs:0<s) (hab:a≤b) :
    (∫ t in Icc a b,f (u+s*t))=s⁻¹*∫ y in Icc (u+s*a) (u+s*b),f y := by
  have hxy : s*a+u≤s*b+u := by nlinarith [mul_le_mul_of_nonneg_left hab hs.le]
  have H := intervalIntegral.integral_comp_mul_add (a:=a) (b:=b) f hs.ne' u
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hxy,smul_eq_mul] at H
  simpa only [integral_Icc_eq_integral_Ioc,add_comm] using H

private theorem left_scaled_prefix (g:ModeDensity) (M u:ℝ) {s a x:ℝ} (hs:0<s) (ha:0<a) (hx:0≤x) :
    (∫ y in Icc 0 x, Real.exp (y/(a/s))/(a/s)*levelPart g.f M (u+s*y)) = leftPrefix g M a u (u+s*x) := by
  let f : ℝ→ℝ := fun z=>Real.exp ((z-u)/a)/a*levelPart g.f M z
  have he : (fun y=>Real.exp (y/(a/s))/(a/s)*levelPart g.f M (u+s*y))=(fun y=>s*f (u+s*y)) := by
    funext y
    have H : y/(a/s)=(u+s*y-u)/a := by field_simp [hs.ne',ha.ne']; ring
    dsimp [f]
    rw [H]
    field_simp [hs.ne',ha.ne']
  rw [he,integral_const_mul,integral_Icc_affine f u hs hx]
  simp only [mul_zero,add_zero]
  rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  rfl

private theorem right_scaled_prefix (g:ModeDensity) (M u:ℝ) {s b x D:ℝ} (hs:0<s) (hb:0<b) (hxD:x≤D) :
    (∫ y in Icc x D, Real.exp ((D-y)/(b/s))/(b/s)*levelPart g.f M (u+s*y)) =
       rightPrefix g M b (u+s*D) (u+s*x) := by
  let f : ℝ→ℝ := fun z=>Real.exp ((u+s*D-z)/b)/b*levelPart g.f M z
  have he : (fun y=>Real.exp ((D-y)/(b/s))/(b/s)*levelPart g.f M (u+s*y))=(fun y=>s*f (u+s*y)) := by
    funext y
    have H : (D-y)/(b/s)=(u+s*D-(u+s*y))/b := by field_simp [hs.ne',hb.ne']; ring
    dsimp [f]
    rw [H]
    field_simp [hs.ne',hb.ne']
  rw [he,integral_const_mul,integral_Icc_affine f u hs hxD,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  rfl

/-- Translate and rescale the normalized split to the actual positive level
interval of the density. -/
theorem weighted_split_actual (hsplit:WeightedSplitHyp) (g:ModeDensity) {M u w a b:ℝ}
    (hM:0<M) (huw:u<w) (ha:0<a) (hb:0<b) (hpos:∀ y∈Ioo u w,M<g.f y) :
    ∃ x∈Ioo u w, leftPrefix g M (a+b) u w≤leftPrefix g M a u x ∧
      rightPrefix g M (a+b) w u≤rightPrefix g M b w x := by
  let s := a+b
  let D := (w-u)/s
  let p := a/s
  let q := b/s
  let F : ℝ→ℝ := fun y=>levelPart g.f M (u+s*y)
  have hs : 0<s := by dsimp [s]; positivity
  have hD : 0<D := div_pos (sub_pos.mpr huw) hs
  have hp : 0<p := div_pos ha hs
  have hq : 0<q := div_pos hb hs
  have hpq : p+q=1 := by dsimp [p,q,s]; field_simp
  have hDend : u+s*D=w := by dsimp [D]; field_simp; ring
  have hFmeas : Measurable F := ((g.measurable.comp (by fun_prop)).sub_const M).max measurable_const
  have hFnn : ∀ y,0≤F y := fun _=>le_max_right _ _
  have hFm : ∀ y, F y≤g.M := by
    intro y; exact max_le (by have H:=g.mode (u+s*y); change g.f (u+s*y)≤g.M at H; linarith) g.M_pos.le
  have hFint : IntegrableOn F (Icc 0 D) := by
    let _ := isFiniteMeasure_restrict.2 (show volume (Icc (0:ℝ) D)<⊤ from by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top).ne
    exact Integrable.of_bound hFmeas.aestronglyMeasurable g.M (ae_of_all _ fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (hFnn y)]; exact hFm y)
  have hFpos : ∀ y∈Ioo 0 D,0<F y := by
    intro y hy
    have hy' : u+s*y∈Ioo u w := by
      refine ⟨by nlinarith [mul_pos hs hy.1],?_⟩
      rw [← hDend]; linarith [mul_lt_mul_of_pos_left hy.2 hs]
    exact (sub_pos.mpr (hpos _ hy')).trans_le (le_max_left _ _)
  obtain ⟨x,hx,hL,hR⟩ := hsplit F D p q hD hp hq hpq hFmeas hFint hFnn hFpos (affine_level_lc g.nonneg g.lc hM u s)
  change (∫ y in Icc 0 x,Real.exp (y/(a/s))/(a/s)*levelPart g.f M (u+s*y)) ≥ (∫ y in Icc 0 D,Real.exp y*levelPart g.f M (u+s*y)) at hL
  change (∫ y in Icc x D,Real.exp ((D-y)/(b/s))/(b/s)*levelPart g.f M (u+s*y)) ≥ (∫ y in Icc 0 D,Real.exp (D-y)*levelPart g.f M (u+s*y)) at hR
  have hLs := left_scaled_prefix g M u hs hs hD.le
  simp only [div_self hs.ne',div_one,hDend] at hLs
  rw [left_scaled_prefix g M u hs ha hx.1.le,hLs] at hL
  have hRs := right_scaled_prefix g M u hs hs (x:=0) hD.le
  simp only [div_self hs.ne',div_one,hDend,mul_zero,add_zero] at hRs
  rw [right_scaled_prefix g M u hs hb hx.2.le,hDend,hRs] at hR
  have hL' : leftPrefix g M s u w≤leftPrefix g M a u (u+s*x) := hL
  have hR' : rightPrefix g M s w u≤rightPrefix g M b w (u+s*x) := hR
  refine ⟨u+s*x,⟨by nlinarith [mul_pos hs hx.1],?_⟩,hL',hR'⟩
  rw [←hDend]; linarith [mul_lt_mul_of_pos_left hx.2 hs]

#print axioms past_prefix_identity
#print axioms future_prefix_identity
#print axioms weighted_split_actual
end ReverseRogozin.Heterogeneous
