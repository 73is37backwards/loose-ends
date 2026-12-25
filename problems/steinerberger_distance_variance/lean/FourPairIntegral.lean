module

public import problems.steinerberger_distance_variance.lean.FourProjection
public import problems.steinerberger_distance_variance.lean.DiskMeanIntegral
public import problems.steinerberger_distance_variance.lean.LowDimFinalAlgebra

@[expose] public section

noncomputable section
namespace DistanceVariance.FourPairIntegral
open MeasureTheory Set Real Function FourProjection ProjectedKernel DiskSlice

/-- Two explicit incomplete beta integrals suffice for the entire four-ball pair mean. -/
lemma cubic_tail (x:ℝ) (hx:x∈Icc (0:ℝ) 1) : (∫ t in x..1,t^3*w t)=(w x)^3/3-(w x)^5/5 := by
  let F:=fun t:ℝ=> -(1-t^2)^((3:ℝ)/2)/3+(1-t^2)^((5:ℝ)/2)/5
  have hc : Continuous F:=by dsimp [F]; fun_prop (disch:=norm_num)
  have hd : ∀ t∈Ioo x 1, HasDerivAt F (t^3*w t) t := by
    intro t ht
    have hh : 0<1-t^2:=by nlinarith only [mul_pos (sub_pos.mpr ht.2) (show 0<1+t by linarith [hx.1,ht.1])]
    have der:=((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2))
    have D:=((der.rpow_const (p:=(3:ℝ)/2) (Or.inl hh.ne')).neg.div_const 3).add ((der.rpow_const (p:=(5:ℝ)/2) (Or.inl hh.ne')).div_const 5)
    convert D using 1
    · rfl
    dsimp; rw [show (3:ℝ)/2-1=1/2 by norm_num,show (5:ℝ)/2-1=(1/2:ℝ)*(3:ℕ) by norm_num,Real.rpow_mul_natCast hh.le,←Real.sqrt_eq_rpow]
    have T : (w t)^2=1-t^2 := Real.sq_sqrt hh.le
    change t^3*w t=_
    simp only [pow_one]; unfold w at *
    nlinarith only [congrArg (fun z:ℝ=> t*Real.sqrt (1-t^2)*z) T]
  have hi : IntervalIntegrable (fun t:ℝ=>t^3*w t) volume x 1:=((continuous_id.pow 3).mul w_cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hc.continuousOn hd hi]
  have h : 0≤1-x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
  have pe (k:ℕ) : (1-x^2)^((k:ℝ)/2)=(w x)^k := by
    rw [show (k:ℝ)/2=(1/2:ℝ)*(k:ℕ) by ring,Real.rpow_mul_natCast h,←Real.sqrt_eq_rpow]; rfl
  have p3:=pe 3; have p5:=pe 5; norm_num only [Nat.cast_ofNat] at p3 p5
  simp [F,p3,p5]; ring

private def μ : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsFiniteMeasure μ :=⟨by simp [μ]⟩
private instance : NullSingletonClass μ :=by dsimp [μ]; infer_instance
private def tri (p:ℝ × ℝ) := if p.1≤p.2 then p.1^2*w p.1*(p.2^3*w p.2+(p.1^2/3)*(p.2*w p.2)) else 0
private lemma tri_i : Integrable tri (μ.prod μ) := by
  let f := fun p:ℝ × ℝ=>p.1^2*w p.1*(p.2^3*w p.2+(p.1^2/3)*(p.2*w p.2))
  have hc : Continuous f:=by dsimp [f]; fun_prop [w]
  have h := hc.continuousOn.integrableOn_compact ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))) (μ:=volume.prod volume)
  have hi : Integrable f (μ.prod μ):=by unfold μ; rw [Measure.prod_restrict]; exact h.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact hi.indicator (measurableSet_le measurable_fst measurable_snd)
private lemma tri_eval : (∫ p,tri p ∂μ.prod μ)=256/14175 := by
  rw [integral_prod _ tri_i]
  let P:=fun x:ℝ=>14/45*x^8-22/45*x^6+2/45*x^4+2/15*x^2
  have hr : ∀ᵐ x ∂μ, (∫ y,tri (x,y) ∂μ)=P x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with x hx
    have hpt : (fun y:ℝ=>tri (x,y)) = (Ici x).indicator (fun y=>x^2*w x*(y^3*w y+(x^2/3)*(y*w y))) := by ext y; by_cases h : x≤y <;> simp [tri,indicator,h]
    have eq : Ici x ∩ Ioc 0 1 = Icc x 1 := by ext y; exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=> ⟨h.1,lt_of_lt_of_le hx.1 h.1,h.2⟩⟩
    rw [hpt,integral_indicator measurableSet_Ici,μ,Measure.restrict_restrict measurableSet_Ici,eq,integral_const_mul,setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=x) (b:=1)).symm,←intervalIntegral.integral_of_le hx.2]
    have ia : IntervalIntegrable (fun y:ℝ=>y^3*w y) volume x 1:=((continuous_id.pow 3).mul w_cont).intervalIntegrable _ _
    have ib : IntervalIntegrable (fun y:ℝ=>(x^2/3)*(y*w y)) volume x 1 :=(continuous_const.mul (continuous_id.mul w_cont)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ia ib,intervalIntegral.integral_const_mul,cubic_tail x ⟨hx.1.le,hx.2⟩,first_tail x ⟨hx.1.le,hx.2⟩]
    have h : (w x)^2=1-x^2:=Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])])
    change x^2*w x*(w x^3/3-w x^5/5+x^2/3*(w x^3/3))=_
    calc
      _ = x^2*((w x^2)^2*(1/3+x^2/9)-(w x^2)^3/5) := by ring
      _ = _ := by rw [h]; dsimp [P]; ring
  rw [integral_congr_ae hr,μ,←intervalIntegral.integral_of_le zero_le_one]
  dsimp only [P]
  have hi (a:ℝ) (k:ℕ) : IntervalIntegrable (fun x:ℝ=>a*x^k) volume 0 1 := (continuous_const.mul (continuous_id.pow k) : Continuous (fun x:ℝ=>a*x^k)).intervalIntegrable 0 1 (μ:=volume)
  have h1 : IntervalIntegrable (fun x:ℝ=>14/45*x^8-22/45*x^6) volume 0 1 := (hi _ _).sub (hi _ _)
  have h2 : IntervalIntegrable (fun x:ℝ=>14/45*x^8-22/45*x^6+2/45*x^4) volume 0 1 := h1.add (hi _ _)
  rw [intervalIntegral.integral_add h2 (hi (2/15) 2),intervalIntegral.integral_add h1 (hi (2/45) 4),intervalIntegral.integral_sub (hi (14/45) 8) (hi (22/45) 6)]
  simp_rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num
/-- The true normalized projected-radius pair scalar integral, with no numerical
approximations and with its null diagonal treated separately. -/
theorem density_row : (∫ a in Ioc (0:ℝ) 1, row a*density a) = (8/(3*π))*fourMean := by
  let C:ℝ := (16/π)^2
  let f:=fun p:ℝ × ℝ=>mean3 p.2 p.1*density p.2*density p.1
  have hpt : ∀ᵐ p ∂μ.prod μ, f p=C*(tri p+tri p.swap) := by
    have hn : ∀ᵐ p:ℝ × ℝ ∂μ.prod μ,p.2≠p.1 := by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · exact ae_of_all _ fun x=>μ.ae_ne x
      · exact (measurableSet_eq_fun measurable_snd measurable_fst).compl
    have hmem : ∀ᵐ x ∂μ,x∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hn,Measure.ae_prod_mem_iff_ae_ae_mem (μ:=μ) (ν:=μ) (s:=Ioc 0 1 ×ˢ Ioc 0 1) (measurableSet_Ioc.prod measurableSet_Ioc) |>.mpr
       (by filter_upwards [hmem] with x hx; filter_upwards [hmem] with y hy; exact ⟨hx,hy⟩)] with ⟨x,y⟩ hneq hxy
    change y≠x at hneq; have hx : 0<x:=hxy.1.1; have hy : 0<y:=hxy.2.1
    rcases lt_or_gt_of_ne hneq with h|h
    · simp only [f,tri,C,mean3,Prod.swap_prod_mk,not_le_of_gt h,h.le,ite_false,ite_true,zero_add]
      unfold density w; field_simp [hx.ne']
    · simp only [f,tri,C,mean3,Prod.swap_prod_mk,not_le_of_gt h,h.le,ite_false,ite_true,add_zero]
      unfold density w; field_simp [hy.ne']
  have hs : Integrable (fun p=>tri p + tri p.swap) (μ.prod μ) := tri_i.add tri_i.swap
  have hi : Integrable f (μ.prod μ) := (hs.const_mul C).congr (hpt.mono fun _ h=>h.symm)
  have htot : (∫ p,f p ∂μ.prod μ) = C*(2*(256/14175)) := by
    rw [integral_congr_ae hpt,integral_const_mul,integral_add (f:=tri) (g:=fun p=>tri p.swap) tri_i tri_i.swap,integral_prod_swap,tri_eval]; ring
  have eq (x:ℝ) : (∫ y,f (x,y) ∂μ)=row x*density x := by exact integral_mul_const (density x) (fun y:ℝ=>mean3 y x*density y)
  rw [integral_prod f hi] at htot; simp_rw [eq] at htot
  change (∫ x,row x*density x ∂μ)=_
  rw [htot]; unfold C fourMean; ring
#print axioms density_row
end DistanceVariance.FourPairIntegral
