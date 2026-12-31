module

public import problems.erdos_0983.lean.phase.Scalar
public import problems.erdos_0983.lean.phase.Parameters
@[expose] public section

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

/-- Polynomial-in-log-log excess exponents satisfy the phase window assumptions. -/
theorem phase_power_window {A : ℝ} (hA : 1<A) {S : ℕ→ℝ}
    (hS : Tendsto (fun n => S n/(L n)^A) atTop (𝓝 1)) :
    Tendsto (fun n => S n/L n) atTop atTop ∧
    Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0) := by
  have hLpow := (tendsto_rpow_atTop (show 0<A-1 by linarith)).comp L_tendsto
  have H := hS.pos_mul_atTop zero_lt_one hLpow
  have hshape : Tendsto (fun n => S n/L n) atTop atTop := by
    apply H.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0] with n hl
    change S n/(L n)^A * (L n)^(A-1) = S n/L n
    rw [Real.rpow_sub hl]
    simp only [Real.rpow_one]
    field_simp [Real.rpow_pos_of_pos hl A |>.ne',hl.ne']
  have hSt := phase_S_atTop hshape
  have hlogS := Real.tendsto_log_atTop.comp hSt
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*A) 1 zero_lt_one).comp L_tendsto
  have hpow : Tendsto (fun n => (L n)^(2*A)/log n) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    change 0<log (n:ℝ) at hn
    change (L n)^(2*A)*exp (-(1:ℝ)*L n) = _
    rw [neg_one_mul,Real.exp_neg,show L n = log (log n) from rfl,Real.exp_log hn]
    rfl
  have H2 : Tendsto (fun n => 4*((L n)^(2*A)/log n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul 4
  refine ⟨hshape,squeeze_zero' ?_ ?_ H2⟩
  · filter_upwards [hlog.eventually_gt_atTop 0,hlogS.eventually_gt_atTop 0] with n hn hs
    exact div_nonneg (sq_nonneg _) (mul_nonneg hs.le hn.le)
  · filter_upwards [hS.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      L_tendsto.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0,
      hlogS.eventually_ge_atTop 1,hlog.eventually_gt_atTop 0] with n hs hl hs0 hls hln
    change 1≤log (S n) at hls
    change 0<log (n:ℝ) at hln
    have hLpowpos := Real.rpow_pos_of_pos hl A
    have h1 := (div_lt_iff₀ hLpowpos).mp hs
    have h2 : S n^2 ≤ 4*(L n)^(2*A) := by
      have hh := mul_self_le_mul_self hs0.le h1.le
      have hr : ((L n)^A)^2 = (L n)^(2*A) := by
        rw [pow_two, ← Real.rpow_add hl]
        congr 1
        ring
      nlinarith only [hh,hr]
    calc
      _ ≤ S n^2/log n := by
        apply (div_le_div_iff₀ (mul_pos (by linarith : 0<log (S n)) hln) hln).mpr
        have hmul := mul_le_mul_of_nonneg_right hls hln.le
        nlinarith only [mul_le_mul_of_nonneg_left hmul (sq_nonneg (S n))]
      _ ≤ _ := by
        rw [← mul_div_assoc]
        exact (div_le_div_iff_of_pos_right hln).mpr h2

theorem phase_power_log_ratio {A : ℝ} (hA : 1<A) {S : ℕ→ℝ}
    (hS : Tendsto (fun n => S n/(L n)^A) atTop (𝓝 1)) :
    Tendsto (fun n => log (S n)/log (L n)) atTop (𝓝 A) := by
  have hshape := (phase_power_window hA hS).1
  have hSt := phase_S_atTop hshape
  have hlogU : Tendsto (fun n => log (S n/(L n)^A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hS
  have hlogL := Real.tendsto_log_atTop.comp L_tendsto
  have H := (hlogU.div_atTop hlogL).add (tendsto_const_nhds (x := A) (f := atTop))
  have H' : Tendsto (fun n => log (S n/(L n)^A)/log (L n)+A) atTop (𝓝 A) := by
    simpa only [zero_add,Function.comp_def] using H
  apply H'.congr'
  filter_upwards [L_tendsto.eventually_gt_atTop 1,hSt.eventually_gt_atTop 0] with n hl hs
  have hl0 : 0<L n := by linarith
  have hlog := Real.log_pos hl
  rw [Real.log_div hs.ne' (Real.rpow_pos_of_pos hl0 A).ne',Real.log_rpow hl0]
  field_simp [hlog.ne']
  ring


theorem phase_power_shape_log_ratio {A : ℝ} (hA : 1<A) {S : ℕ→ℝ}
    (hS : Tendsto (fun n => S n/(L n)^A) atTop (𝓝 1)) :
    Tendsto (fun n => log (S n/L n)/log (L n)) atTop (𝓝 (A-1)) := by
  have H := (phase_power_log_ratio hA hS).sub (tendsto_const_nhds (x := (1:ℝ)) (f := atTop))
  have hSt := phase_S_atTop (phase_power_window hA hS).1
  apply H.congr'
  filter_upwards [L_tendsto.eventually_gt_atTop 1,hSt.eventually_gt_atTop 0] with n hl hs
  have hl0 : 0<L n := by linarith
  simp only [Real.log_div hs.ne' hl0.ne']
  field_simp [(Real.log_pos hl).ne']

/-- The two mechanisms produce the exact power-window phase transition. -/
theorem phase_power_scale {A : ℝ} (hA : 1<A) {S : ℕ→ℝ}
    (hS : Tendsto (fun n => S n/(L n)^A) atTop (𝓝 1)) :
    Tendsto (fun n => phaseScale n (S n)*log (L n)/(L n)^A)
      atTop (𝓝 (max (1/(A-1)) (4/A))) := by
  have h1 := hS.div (phase_power_shape_log_ratio hA hS) (by linarith : A-1≠0)
  have h2 := (hS.div (phase_power_log_ratio hA hS) (by linarith : A≠0)).const_mul 4
  have H := h1.max h2
  have H' : Tendsto (fun n => max ((S n/(L n)^A)/(log (S n/L n)/log (L n)))
      (4*((S n/(L n)^A)/(log (S n)/log (L n))))) atTop (𝓝 (max (1/(A-1)) (4/A))) := by
    have heq : max (1/(A-1)) (4*(1/A)) = max (1/(A-1)) (4/A) := by
      rw [mul_one_div]
    rw [← heq]
    exact H
  apply H'.congr'
  filter_upwards [L_tendsto.eventually_gt_atTop 1,
    (phase_S_atTop (phase_power_window hA hS).1).eventually_gt_atTop 1,
    ((Real.tendsto_log_atTop.comp (phase_power_window hA hS).1)).eventually_gt_atTop 0] with n hl hs hls
  have hl0 : 0<L n := by linarith
  have hLp := Real.rpow_pos_of_pos hl0 A
  have hlogL := Real.log_pos hl
  have hlogS := Real.log_pos hs
  change 0<log (S n/L n) at hls
  rw [phaseScale, max_mul_of_nonneg _ _ hlogL.le, ← max_div_div_right hLp.le]
  congr 1 <;> field_simp [hLp.ne',hlogL.ne',hlogS.ne',hls.ne']

theorem phase_power_crossover {A : ℝ} (hA : 1<A) :
    4/A ≤ 1/(A-1) ↔ A ≤ 4/3 := by
  rw [div_le_div_iff₀ (by linarith : 0<A) (by linarith : 0<A-1)]
  constructor <;> intro H <;> linarith

end Erdos983Intermediate.Param
