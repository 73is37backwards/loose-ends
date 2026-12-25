module

public import problems.fu_li_reverse_rogozin.lean.DensityDomination
public import problems.fu_li_reverse_rogozin.lean.QuantileTransport

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

theorem domination_forbids_open_high_set {f:ℝ→ℝ} {C t:ℝ} (hC:0≤C)
    (hdom:densityMeasure f≤ENNReal.ofReal C • volume) (ht:C<t)
    {U:Set ℝ} (hU:IsOpen U) (hne:U.Nonempty) (hf:∀y∈U,t≤f y) : False := by
  obtain ⟨x,hx⟩:=hne
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hU x hx
  let B:=ball x ε
  have hn : (volume:Measure ℝ) B≠0 := (measure_ball_pos _ _ hε).ne'
  have hfin : (volume:Measure ℝ) B≠⊤ := measure_ball_lt_top.ne
  have H := hdom B
  rw [densityMeasure,withDensity_apply _ measurableSet_ball,smul_apply,smul_eq_mul] at H
  have H' : ENNReal.ofReal t*volume B ≤ ∫⁻ y in B, ENNReal.ofReal (f y) := by
    rw [←setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_ball] with y hy
    exact ENNReal.ofReal_le_ofReal (hf y (hball hy))
  have hT : ENNReal.ofReal C < ENNReal.ofReal t := (ENNReal.ofReal_lt_ofReal_iff (hC.trans_lt ht)).mpr ht
  exact (not_lt_of_ge (H'.trans H)) (by simpa only [mul_comm] using ENNReal.mul_lt_mul_right hn hfin hT)

theorem density_domination_lc {f:ℝ→ℝ} {C:ℝ} (hC:0≤C)
    (hn:∀x,0≤f x) (hi:∫ x, f x=1) (hLC:LogConcave f)
    (hdom:densityMeasure f≤ENNReal.ofReal C • volume) :
    ∀ x, f x≤C := by
  intro x
  by_contra! h
  have hx : 0<f x := hC.trans_lt h
  obtain ⟨y,hyx,hy⟩ : ∃ y:ℝ, y≠x ∧ 0<f y := by
    by_contra! H
    have H0 : f =ᵐ[(volume:Measure ℝ)] fun _=>0 := by
      have Hne : ∀ᵐ y ∂(volume:Measure ℝ), y≠x := by rw [ae_iff]; simp
      filter_upwards [Hne] with y hy
      exact le_antisymm (H y hy) (hn y)
    rw [integral_congr_ae H0,integral_zero] at hi
    norm_num at hi
  let t:ℝ:=(f x+C)/2
  have ht:C<t:=by dsimp [t]; linarith
  have ht':t<f x:=by dsimp [t]; linarith
  let P:ℝ→ℝ:=fun r => f x^(1-r)*f y^r
  have hP:Continuous P := by unfold P; fun_prop
  have hP0:P 0=f x:=by simp [P]
  have hopen:IsOpen {r:ℝ| t<P r}:=isOpen_lt continuous_const hP
  obtain ⟨δ,hδ,Hδ⟩ := Metric.isOpen_iff.mp hopen 0 (by change t<P 0; rw [hP0]; exact ht')
  let r0 := min δ 1 / 2
  have hr0 : 0<r0 := by dsimp [r0]; positivity
  have hr01 : r0<1 := by dsimp [r0]; linarith [min_le_right δ (1:ℝ)]
  have hr0δ : r0<δ := by dsimp [r0]; linarith [min_le_left δ (1:ℝ)]
  let R : ℝ→ℝ:=fun z=>(z-x)/(y-x)
  have hc : Continuous R := by unfold R; fun_prop
  let U:= {z:ℝ|0<R z}∩{z:ℝ|R z<1}∩{z:ℝ|t<P (R z)}
  have hU : IsOpen U := ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).inter
    (isOpen_lt continuous_const (hP.comp hc))
  let z0:ℝ:=(1-r0)*x+r0*y
  have H0 : R z0=r0 := by unfold R z0; field_simp [sub_ne_zero.mpr hyx]; ring
  have hz0 : z0∈U := by
    refine ⟨⟨by change 0<R z0; rw [H0]; exact hr0,by change R z0<1; rw [H0]; exact hr01⟩,?_⟩
    change t<P (R z0)
    rw [H0]
    apply Hδ
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr0]
    exact hr0δ
  apply domination_forbids_open_high_set hC hdom ht hU ⟨z0,hz0⟩
  intro z hz
  have hh : (1-R z)*x+R z*y=z := by unfold R; field_simp [sub_ne_zero.mpr hyx]; ring
  have H := hLC x y (R z) hz.1.1 hz.1.2
  rw [hh] at H
  exact hz.2.le.trans H

theorem ModeDensity.domination {d:ModeDensity} {C:ℝ} (hC:0≤C)
    (hdom:densityMeasure d.f≤ENNReal.ofReal C • volume) : ∀ x, d.f x≤C :=
  density_domination_lc hC d.nonneg d.normalized d.lc hdom

end ReverseRogozin
#print axioms ReverseRogozin.density_domination_lc
