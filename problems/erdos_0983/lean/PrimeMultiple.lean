module

public import problems.erdos_0983.lean.Lower
public import problems.erdos_0983.lean.PrimeBand
@[expose] public section

namespace Erdos983Intermediate
open Filter Real Asymptotics
open scoped Topology
open Param

noncomputable def multipleK (ell : ℝ) (n : ℕ) : ℕ := ⌊ell*(n.primeCounting:ℝ)⌋₊

private theorem pnt_normalized : Tendsto (fun n : ℕ =>
    (n.primeCounting:ℝ)/((n:ℝ)/Real.log n)) atTop (𝓝 1) := by
  have hP := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  have hc : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,Pi.div_apply,Nat.floor_natCast] using hP.comp hc

private theorem log_over_n_zero : Tendsto (fun n:ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hc

private theorem multipleK_ge_prime {ell : ℝ} (hell : 1 < ell) (n : ℕ) :
    n.primeCounting ≤ multipleK ell n := by
  unfold multipleK
  apply Nat.le_floor
  nlinarith [mul_nonneg (show 0≤ell-1 by linarith) (show (0:ℝ)≤n.primeCounting by positivity)]

private theorem multipleK_normalized {ell : ℝ} (hell : 1 < ell) :
    Tendsto (fun n:ℕ => (multipleK ell n:ℝ)/((n:ℝ)/Real.log n)) atTop (𝓝 ell) := by
  have hUpper : Tendsto (fun n:ℕ => ell*((n.primeCounting:ℝ)/((n:ℝ)/Real.log n))) atTop (𝓝 ell) := by
    simpa using pnt_normalized.const_mul ell
  have hLower : Tendsto (fun n:ℕ => ell*((n.primeCounting:ℝ)/((n:ℝ)/Real.log n))-
      Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 ell) := by
    simpa using hUpper.sub log_over_n_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hnR : (1:ℝ)<n := by exact_mod_cast hn
    have hpos : (0:ℝ)<(n:ℝ)/Real.log n := div_pos (by linarith) (Real.log_pos hnR)
    have hfloor := Nat.lt_floor_add_one (ell*(n.primeCounting:ℝ))
    have hd : Real.log (n:ℝ)/(n:ℝ) = 1/((n:ℝ)/Real.log n) := by field_simp
    rw [hd, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right (by change ell*(n.primeCounting:ℝ)-1 ≤ (⌊ell*(n.primeCounting:ℝ)⌋₊:ℝ); linarith) hpos.le
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hnR : (1:ℝ)<n := by exact_mod_cast hn
    have hpos : (0:ℝ)<(n:ℝ)/Real.log n := div_pos (by linarith) (Real.log_pos hnR)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact Nat.floor_le (mul_nonneg (by linarith) (by positivity))

/-- The excess over the prime count has the normalized asymptotic ell−1. -/
theorem multiple_excess_normalized {ell : ℝ} (hell : 1 < ell) :
    Tendsto (fun n:ℕ => (excess n (multipleK ell n):ℝ)/((n:ℝ)/Real.log n)) atTop (𝓝 (ell-1)) := by
  apply ((multipleK_normalized hell).sub pnt_normalized).congr
  intro n
  simp only [excess, Nat.cast_sub (multipleK_ge_prime hell n), sub_div]

/-- The floored prime-count multiple has vanishing density. -/
theorem multipleK_density_zero {ell : ℝ} (hell : 1 < ell) :
    Tendsto (fun n:ℕ => (multipleK ell n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun n:ℕ => ell*((n.primeCounting:ℝ)/(n:ℝ))) atTop (𝓝 0) := by
    simpa using prime_counting_density_zero.const_mul ell
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ H
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.floor_le (mul_nonneg (by linarith) (by positivity))

theorem multipleK_eventually_range {ell : ℝ} (hell : 1 < ell) :
    ∀ᶠ n:ℕ in atTop, n.primeCounting < multipleK ell n ∧ multipleK ell n ≤ n := by
  filter_upwards [(multiple_excess_normalized hell).eventually (lt_mem_nhds (show (0:ℝ)<ell-1 by linarith)),
    (multipleK_density_zero hell).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop (1:ℕ)] with n ht hk hn
  have hnR : (1:ℝ)<n := by exact_mod_cast hn
  have hpos : (0:ℝ)<(n:ℝ)/Real.log n := div_pos (by linarith) (Real.log_pos hnR)
  have htex : (0:ℝ)<(excess n (multipleK ell n):ℝ) := (div_pos_iff_of_pos_right hpos).mp ht
  have htn : 0 < excess n (multipleK ell n) := by exact_mod_cast htex
  have hkn := (div_lt_iff₀ (show (0:ℝ)<n by linarith)).mp hk
  have hkn' : multipleK ell n < n := by exact_mod_cast (show (multipleK ell n:ℝ)<n by simpa using hkn)
  exact ⟨by unfold excess at htn; omega,hkn'.le⟩

/-- The exact logarithmic rate for the excess tends to one. -/
theorem multipleK_exponent_one {ell : ℝ} (hell : 1 < ell) :
    Tendsto (fun n:ℕ => exponent n (multipleK ell n)) atTop (𝓝 1) := by
  have ht := multiple_excess_normalized hell
  have hlog : Tendsto (fun n:ℕ => Real.log ((excess n (multipleK ell n):ℝ)/((n:ℝ)/Real.log n)))
      atTop (𝓝 (Real.log (ell-1))) := (Real.continuousAt_log (show ell-1 ≠ 0 by linarith)).tendsto.comp ht
  have hLinv : Tendsto (fun n:ℕ => (L n)⁻¹) atTop (𝓝 0) := L_tendsto.inv_tendsto_atTop
  have H : Tendsto (fun n:ℕ => 1-Real.log ((excess n (multipleK ell n):ℝ)/((n:ℝ)/Real.log n))*(L n)⁻¹)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hlog.mul hLinv)
  apply H.congr'
  filter_upwards [multipleK_eventually_range hell,eventually_gt_atTop (1:ℕ),L_tendsto.eventually_gt_atTop 0] with n hn hn1 hl
  have hnR : (1:ℝ)<n := by exact_mod_cast hn1
  have hnp : (0:ℝ)<n := by linarith
  have hlnp : 0 < Real.log n := Real.log_pos hnR
  have htp : (0:ℝ)<(excess n (multipleK ell n):ℝ) := by exact_mod_cast excess_pos hn.1
  unfold exponent
  rw [Real.log_div hnp.ne' htp.ne', Real.log_div htp.ne' (div_pos hnp hlnp).ne',
    Real.log_div hnp.ne' hlnp.ne']
  change 1-(Real.log (excess n (multipleK ell n):ℝ) - (Real.log n- L n))*(L n)⁻¹ = _
  field_simp [hl.ne']
  ring

/-- The fixed logarithmic window with constant C=2 contains these excesses eventually. -/
theorem multipleK_excess_window {ell : ℝ} (hell : 1 < ell) :
    ∀ᶠ n:ℕ in atTop, (n:ℝ)*Real.exp (-2*L n) ≤ (excess n (multipleK ell n):ℝ) := by
  filter_upwards [multipleK_eventually_range hell,(multipleK_exponent_one hell).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ)<2)),eventually_gt_atTop (0:ℕ),L_tendsto.eventually_gt_atTop 0] with n hn he hnp hl
  rw [excess_exp_eq hnp (excess_pos hn.1) hl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg he.le) hl.le

end Erdos983Intermediate
