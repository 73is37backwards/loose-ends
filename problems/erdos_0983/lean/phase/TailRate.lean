module
public import Mathlib.Data.Nat.Factorial.Basic
public import problems.erdos_0983.lean.phase.Parameters
@[expose] public section

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

/-- An elementary factorial estimate is sufficient for the growing prime-factor
tail. No uniform Sathe–Selberg estimate is used. -/
theorem harmonic_rate_lower {S : ℕ→ℝ} {m : ℕ→ℕ} (e c : ℝ)
    (he : 0<e) (he' : e<1) (hc : 0<c)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hm : ∀ᶠ n in atTop, 0<m n ∧ (m n:ℝ) ≤ (1-e)*R (S n) (L n)) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*exp (-S n) ≤ (c*n/log n)*((L n/4)^m n/(m n).factorial) := by
  have hlogSL := tendsto_log_atTop.comp hSL
  have hL := L_tendsto
  let C := (4/e)*(1+|log c|)
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [hm,hS.eventually_ge_atTop 1,hL.eventually_ge_atTop 1,
    hlogSL.eventually_ge_atTop (max 1 (4*log 4/e)),
    hSL.eventually_ge_atTop C,eventually_gt_atTop (1:ℕ)] with n hm' hSn hLn hlogSL' hSL' hn
  have hL0 : 0<L n := by linarith
  have hS0 : 0<S n := by linarith
  have hnR : (1:ℝ)<n := by exact_mod_cast hn
  have hlogn : 0<log (n:ℝ) := log_pos hnR
  change max (1:ℝ) (4*log 4/e) ≤ log (S n/L n) at hlogSL'
  let A := log (S n/L n)
  have hA1 : 1≤A := le_max_left _ _ |>.trans hlogSL'
  have hA0 : 0<A := by linarith
  have hA4 : 4*log 4/e≤A := le_max_right _ _ |>.trans hlogSL'
  have hmpos : (0:ℝ)<m n := by exact_mod_cast hm'.1
  have hmR : (m n:ℝ)≤(1-e)*S n/A := by
    simpa [R,A, mul_div_assoc] using hm'.2
  have hmul := (le_div_iff₀ hA0).mp hmR
  have hmS : (m n:ℝ) ≤ S n := by
    have H := mul_le_mul_of_nonneg_left hA1 hmpos.le
    nlinarith [mul_nonneg he.le hS0.le]
  have hlog : log (4*(m n:ℝ)/L n) ≤ A+log 4 := by
    calc
      _ ≤ log (4*S n/L n) := log_le_log (by positivity) (div_le_div_of_nonneg_right (by gcongr) hL0.le)
      _ = _ := by
        dsimp [A]
        rw [mul_div_assoc,log_mul (by norm_num) (div_ne_zero hS0.ne' hL0.ne')]
        ring
  have hlog4 : 0≤log (4:ℝ) := log_nonneg (by norm_num)
  have hlog4A : log 4 ≤ e*A/4 := by
    have H := (div_le_iff₀ he).mp hA4
    nlinarith
  have hcost : (m n:ℝ)*log (4*(m n:ℝ)/L n) ≤ (1-e/2)*S n := by
    have H := mul_le_mul_of_nonneg_left hlog hmpos.le
    have J := mul_le_mul_of_nonneg_left hlog4A hmpos.le
    have K := mul_le_mul_of_nonneg_left hmul (show 0≤e/4 by positivity)
    have hrem := mul_nonneg (sq_nonneg e) hS0.le
    nlinarith only [H,J,K,hmul,hrem,mul_nonneg he.le hS0.le]
  have hLS : L n+|log c|≤(e/2)*S n := by
    have H := (le_div_iff₀ hL0).mp hSL'
    have hL' := mul_le_mul_of_nonneg_left hLn (abs_nonneg (log c))
    dsimp [C] at H
    have J := mul_le_mul_of_nonneg_left H (show 0≤e/4 by positivity)
    field_simp [he.ne'] at J
    nlinarith [hL',mul_nonneg he.le hS0.le]
  have hfact : ((m n).factorial:ℝ) ≤ (m n:ℝ)^m n := by exact_mod_cast Nat.factorial_le_pow (m n)
  have hfactpos : (0:ℝ)<(m n).factorial := by exact_mod_cast Nat.factorial_pos (m n)
  have hratio : (L n/4)^m n/(m n).factorial ≥ exp (-(1-e/2)*S n) := by
    calc
      _ ≥ (L n/4)^m n/(m n:ℝ)^m n :=
        div_le_div_of_nonneg_left (by positivity) hfactpos hfact
      _ = (L n/(4*m n))^m n := by rw [← div_pow]; congr 1; field_simp [hmpos.ne']
      _ = exp (-(m n:ℝ)*log (4*(m n:ℝ)/L n)) := by
        rw [show L n/(4*m n) = (4*(m n:ℝ)/L n)⁻¹ by field_simp [hmpos.ne',hL0.ne'],
          ← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.mpr (by positivity)),Real.log_inv]
        congr 1
        ring
      _ ≥ _ := by
        apply Real.exp_le_exp.mpr
        linarith
  have hsmall : exp (-S n) ≤ (c/log n)*exp (-(1-e/2)*S n) := by
    rw [← Real.exp_log (div_pos hc hlogn),← Real.exp_add,Real.log_div hc.ne' hlogn.ne']
    apply Real.exp_le_exp.mpr
    change -S n ≤ log c-L n+(-(1-e/2)*S n)
    linarith [neg_abs_le (log c)]
  calc
    _ ≤ (n:ℝ)*((c/log n)*exp (-(1-e/2)*S n)) := by gcongr
    _ = (c*n/log n)*exp (-(1-e/2)*S n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)

end Erdos983Intermediate.Phase
