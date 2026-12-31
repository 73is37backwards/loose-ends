module
public import problems.erdos_0983.lean.growth.UnifiedFiller
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def logScaleAll (n : ℕ) (s : ℝ) : ℝ :=
  max (log (Growth.L n)) (max (log s) (s^2/Growth.X n/4))

/-- Finite logarithmic-deficit shape, including zero, implies the
logarithmic size of the extremal function is log L. -/
theorem finite_shape_log_f {k φ : ℕ→ℕ} (ld : Param.PublishedLD)
    (mm : Param.PublishedMertens) (hφ:StrictMono φ) {a:ℝ} (ha:0≤a)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hlim:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/log (L (φ i))) atTop (𝓝 1) := by
  have hN := hφ.tendsto_atTop
  have hS := (Phase.sparse_S_top hk hsmall).comp hN
  have hL := L_tendsto.comp hN
  have hlogL := Real.tendsto_log_atTop.comp hL
  have hratio := Phase.finite_subseq ld mm k φ hφ a ha hk hsmall (by exact hlim)
  have hscale := Param.combinedScale_finite_bridge ha hN hS (by exact hlim)
  have hratioL : Tendsto (fun i=>(f (k (φ i)) (φ i):ℝ)/L (φ i)) atTop (𝓝 (Param.rateInverse a)) := by
    have H := hratio.mul hscale
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hl
    have hC : 0<Param.combinedScale (φ i) (Phase.S k (φ i)) := by
      apply lt_of_lt_of_le _ (le_max_left _ _)
      unfold Param.L
      exact mul_pos hl ((show 0<(1:ℝ) by norm_num).trans_le (Param.rateInverse_ge_one _))
    change (f (k (φ i)) (φ i):ℝ)/Param.combinedScale (φ i) (Phase.S k (φ i)) *
      (Param.combinedScale (φ i) (Phase.S k (φ i))/L (φ i)) = _
    field_simp [hC.ne']
  have hc : 0<Param.rateInverse a := (show 0<(1:ℝ) by norm_num).trans_le (Param.rateInverse_ge_one a)
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp hratioL
  have hterm : Tendsto (fun i=>log ((f (k (φ i)) (φ i):ℝ)/L (φ i))/log (L (φ i))) atTop (𝓝 0) :=
    hlog.div_atTop hlogL
  have H := hterm.const_add 1
  simp only [add_zero] at H
  apply H.congr'
  filter_upwards [hL.eventually_gt_atTop 1,hratioL.eventually_const_lt hc] with i hl hf
  change 1<L (φ i) at hl
  have hl0 : 0<L (φ i) := by linarith
  have hf0 : 0<(f (k (φ i)) (φ i):ℝ) := by
    exact (div_pos_iff.mp hf).resolve_right (fun h=>not_lt_of_ge hl0.le h.2) |>.1
  change 1 + log ((f (k (φ i)) (φ i):ℝ)/L (φ i))/log (L (φ i)) = _
  rw [Real.log_div hf0.ne' hl0.ne']
  field_simp [(Real.log_pos hl).ne']
  ring

/-- The unified proposed logarithmic scale is log L in every finite shape. -/
theorem finite_shape_log_scale {k φ : ℕ→ℕ} (hφ:StrictMono φ) {a:ℝ} (ha:0≤a)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hlim:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i=>max (log (L (φ i))) (max (log (Phase.S k (φ i))) (H (Phase.S k) (φ i)/4)) /
      log (L (φ i))) atTop (𝓝 1) := by
  have hN := hφ.tendsto_atTop
  have hS := (Phase.sparse_S_top hk hsmall).comp hN
  have hL := L_tendsto.comp hN
  have hX := X_tendsto.comp hN
  have hlogL := Real.tendsto_log_atTop.comp hL
  have ha1 : 0<a+1 := by linarith
  have hSbound : ∀ᶠ i in atTop, Phase.S k (φ i)≤(a+1)*L (φ i) := by
    filter_upwards [hlim.eventually_lt_const (show a<a+1 by linarith),hL.eventually_gt_atTop 0] with i hi hl
    exact ((div_lt_iff₀ hl).mp hi).le
  have hHzero : Tendsto (fun i=>H (Phase.S k) (φ i)) atTop (𝓝 0) := by
    have H := ((L_power_X_zero 2).comp hN).const_mul ((a+1)^2)
    simp only [mul_zero] at H
    apply squeeze_zero' ?_ ?_ H
    · filter_upwards [hX.eventually_gt_atTop 0] with i hx
      change 0<X (φ i) at hx
      change 0≤(Phase.S k (φ i))^2/X (φ i)
      positivity
    · filter_upwards [hSbound,hS.eventually_gt_atTop 0,hX.eventually_gt_atTop 0] with i hs hS0 hx
      change 0<Phase.S k (φ i) at hS0
      change 0<X (φ i) at hx
      change (Phase.S k (φ i))^2/X (φ i)≤(a+1)^2*((L (φ i))^2/X (φ i))
      have J := mul_self_le_mul_self hS0.le hs
      have J' : (Phase.S k (φ i))^2≤(a+1)^2*(L (φ i))^2 := by nlinarith only [J]
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right J' hx.le
  have hterm := (hlogL.inv_tendsto_atTop.const_mul (log (a+1))).add ((hHzero.div_const 4).div_atTop hlogL)
  have hupper : Tendsto (fun i=>1+log (a+1)/log (L (φ i))+H (Phase.S k) (φ i)/4/log (L (φ i))) atTop (𝓝 1) := by
    simp only [mul_zero,zero_add] at hterm
    have H' := hterm.const_add 1
    simp only [add_zero] at H'
    apply H'.congr'
    exact Eventually.of_forall (fun i=>by simp only [Pi.inv_apply,Function.comp_apply,div_eq_mul_inv]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 1] with i hl
    have hlog : 0<log (L (φ i)) := Real.log_pos hl
    exact (le_div_iff₀ hlog).mpr (by simp)
  · filter_upwards [hSbound,hS.eventually_gt_atTop 0,hL.eventually_gt_atTop 1,hX.eventually_gt_atTop 0] with i hs hS0 hL1 hX0
    change 0<Phase.S k (φ i) at hS0
    change 1<L (φ i) at hL1
    change 0<X (φ i) at hX0
    have hl0 : 0<L (φ i) := by linarith
    have hlog : 0<log (L (φ i)) := Real.log_pos hL1
    have hlogA : 0≤log (a+1) := Real.log_nonneg (by linarith)
    have hH0 : 0≤H (Phase.S k) (φ i) := by unfold H; positivity
    have hlogS : log (Phase.S k (φ i))≤log (a+1)+log (L (φ i)) := by
      have H := Real.log_le_log hS0 hs
      rw [Real.log_mul ha1.ne' hl0.ne'] at H
      exact H
    have hmax : max (log (L (φ i))) (max (log (Phase.S k (φ i))) (H (Phase.S k) (φ i)/4))≤
        log (L (φ i))+log (a+1)+H (Phase.S k) (φ i)/4 := by
      apply max_le (by linarith)
      exact max_le (by linarith) (by linarith)
    have J := div_le_div_of_nonneg_right hmax hlog.le
    rw [add_div,add_div,div_self hlog.ne'] at J
    exact J

/-- Original finite-shape subsequence, now in the unified logarithmic scale. -/
theorem finite_shape_log_ratio {k φ : ℕ→ℕ} (ld:Param.PublishedLD)
    (mm:Param.PublishedMertens) (hφ:StrictMono φ) {a:ℝ} (ha:0≤a)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hlim:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/
      max (log (L (φ i))) (max (log (Phase.S k (φ i))) (H (Phase.S k) (φ i)/4))) atTop (𝓝 1) := by
  have H := (finite_shape_log_f ld mm hφ ha hk hsmall hlim).div
    (finite_shape_log_scale hφ ha hk hsmall hlim) one_ne_zero
  rw [div_self one_ne_zero] at H
  apply H.congr'
  filter_upwards [(L_tendsto.comp hφ.tendsto_atTop).eventually_gt_atTop 1] with i hi
  change 1<L (φ i) at hi
  change log (f (k (φ i)) (φ i):ℝ)/log (L (φ i))/(max (log (L (φ i))) (max (log (Phase.S k (φ i))) (Growth.H (Phase.S k) (φ i)/4))/log (L (φ i))) = _
  rw [div_div_div_cancel_right₀ (Real.log_pos hi).ne']

theorem finite_log_subseq {k φ : ℕ→ℕ} (ld:Param.PublishedLD)
    (mm:Param.PublishedMertens) (hφ:StrictMono φ) {a:ℝ} (ha:0≤a)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hlim:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/logScaleAll (φ i) (Phase.S k (φ i))) atTop (𝓝 1) :=
  finite_shape_log_ratio ld mm hφ ha hk hsmall hlim

#print axioms finite_log_subseq
#print axioms finite_shape_log_f
#print axioms finite_shape_log_scale
#print axioms finite_shape_log_ratio
end Erdos983Intermediate.Growth
