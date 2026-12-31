module
public import problems.erdos_0983.lean.growth.HypergraphLower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology BigOperators

/-- Extract the exact finite sampling-capacity and numerical union bounds
from logarithmic estimates, including all constant factors. -/
theorem hypergraph_numeric_from_logs {d r t M N : ℕ} {X S β θ ε α : ℝ}
    (ht:0<t) (hM:0<M) (hN:0<N) (hr:1≤r) (_hd:2≤d)
    (htEq:(t:ℝ)=exp (X-S))
    (hMlog:log (M:ℝ)≤β*S)
    (hE:X-ε*S≤log ((d.factorial:ℝ)*N))
    (hF:log (d.factorial:ℝ)≤θ*S)
    (hrate:(d:ℝ)*log (r:ℝ)≤α*S)
    (hXt:β*S≤X-S)
    (hcount:log 2≤(1-ε-θ)*S)
    (hB:2+2*log 2≤(1-ε-β-α)*S) :
    t+M≤N ∧ (exp 1)^2 * (t+M:ℕ) * M * (r:ℝ)^(d-2) / ((d.factorial:ℝ)*N) ≤ 1/2 := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hr' : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hf' : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hC : 0<(d.factorial:ℝ)*N := mul_pos hf' hN'
  have hMr : (M:ℝ)≤t := by
    rw [← Real.exp_log hM',htEq]
    exact Real.exp_le_exp.mpr (hMlog.trans hXt)
  have hlogt : log (t:ℝ)=X-S := by rw [htEq,Real.log_exp]
  have hT : (0:ℝ)<(t+M:ℕ) := by positivity
  have hTlog : log ((t+M:ℕ):ℝ)≤X-S+log 2 := by
    have H := Real.log_le_log hT (show ((t+M:ℕ):ℝ)≤2*(t:ℝ) by push_cast; linarith)
    rw [Real.log_mul (by norm_num) ht'.ne',hlogt] at H
    linarith
  have hNlog : X-(ε+θ)*S≤log (N:ℝ) := by
    rw [Real.log_mul hf'.ne' hN'.ne'] at hE
    linarith
  constructor
  · have H : log ((t+M:ℕ):ℝ)≤log (N:ℝ) := by linarith
    exact_mod_cast (Real.log_le_log_iff hT hN').mp H
  · let Q := (exp 1)^2 * (t+M:ℕ) * M * (r:ℝ)^(d-2) / ((d.factorial:ℝ)*N)
    have hQ : 0<Q := by dsimp [Q]; positivity
    apply (Real.log_le_log_iff hQ (by norm_num : (0:ℝ)<1/2)).mp
    dsimp [Q]
    rw [Real.log_div (by positivity) hC.ne', Real.log_mul (by positivity) (pow_ne_zero _ hr'.ne'),
        Real.log_mul (by positivity) hM'.ne', Real.log_mul (by positivity) hT.ne',
        Real.log_pow,Real.log_exp,Real.log_pow,Real.log_div (by norm_num) (by norm_num)]
    rw [Real.log_one, zero_sub]
    have hrlog : 0≤log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    have hrate' : ((d-2:ℕ):ℝ)*log (r:ℝ)≤α*S :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 2) hrlog).trans hrate
    norm_num
    push_cast at hTlog
    linarith

/-- Eventual logarithmic gate. The constants encode the strict scalar margin;
all remaining hypotheses are direct positive quantities and sourced estimates. -/
theorem hypergraph_numeric_eventual {S X : ℕ→ℝ} {d r t M N : ℕ→ℕ}
    {β θ ε α : ℝ}
    (hS : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n => S n/X n) atTop (𝓝 0))
    (hX : Tendsto X atTop atTop)
    (hcount : ε+θ<1) (hmargin : ε+β+α<1)
    (hpos : ∀ᶠ n in atTop, 0<t n ∧ 0<M n ∧ 0<N n ∧ 1≤r n ∧ 2≤d n)
    (htEq : ∀ᶠ n in atTop, (t n:ℝ)=exp (X n-S n))
    (hMlog : ∀ᶠ n in atTop, log (M n:ℝ)≤β*S n)
    (hE : ∀ᶠ n in atTop, X n-ε*S n≤log (((d n).factorial:ℝ)*N n))
    (hF : ∀ᶠ n in atTop, log ((d n).factorial:ℝ)≤θ*S n)
    (hrate : ∀ᶠ n in atTop, (d n:ℝ)*log (r n:ℝ)≤α*S n) :
    ∀ᶠ n in atTop, t n+M n≤N n ∧ (exp 1)^2 * (t n+M n:ℕ) * M n *
      (r n:ℝ)^(d n-2) / (((d n).factorial:ℝ)*N n) ≤ 1/2 := by
  have hXt : ∀ᶠ n in atTop, β*S n≤X n-S n := by
    have H : Tendsto (fun n => (β+1)*(S n/X n)) atTop (𝓝 ((β+1)*0)) := tendsto_const_nhds.mul hSX
    filter_upwards [hX.eventually_gt_atTop 0,H.eventually (Iio_mem_nhds (by simp : (β+1)*0<1))] with n hn hH
    have H' := (div_lt_iff₀ hn).mp (show (β+1)*S n/X n<1 by simpa [mul_div_assoc] using hH)
    linarith
  have hc : ∀ᶠ n in atTop, log 2≤(1-ε-θ)*S n := by
    exact (hS.const_mul_atTop (by linarith : 0<1-ε-θ)).eventually_ge_atTop _
  have hb : ∀ᶠ n in atTop, 2+2*log 2≤(1-ε-β-α)*S n := by
    exact (hS.const_mul_atTop (by linarith : 0<1-ε-β-α)).eventually_ge_atTop _
  filter_upwards [hpos,htEq,hMlog,hE,hF,hrate,hXt,hc,hb] with n hp ht hm he hf hr hxt hc hb
  exact hypergraph_numeric_from_logs hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 ht hm he hf hr hxt hc hb

end Erdos983Intermediate.Growth
