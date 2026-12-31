module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellHarmonic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Lower Abel summation: a uniform linear lower bound for partial counts gives
logarithmic reciprocal mass on an interval, less its initial endpoint. -/
theorem shell_harmonic_lower_strong (f:ℕ→ℝ) {v u:ℕ} (hv:1≤v) (hvu:v≤u)
    {c:ℝ} (hc:0≤c) (_hf:∀ a,0≤f a)
    (hsum:∀k∈Icc v u,c*(k:ℝ)≤∑ n∈Icc 1 k,f n) :
    (∑ n∈Icc 1 u,f n)/(u:ℝ)-(∑ n∈Icc 1 v,f n)/(v:ℝ)+c/2*(log (u:ℝ)-log (v:ℝ))
      ≤ ∑ n∈Ioc v u,f n/(n:ℝ) := by
  revert hsum
  refine Nat.le_induction ?_ ?_ u hvu
  · intro _
    simp
  intro k hk ih hsum
  have hk1:1≤k:=hv.trans hk
  have hkr:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hkR:0<(k:ℝ)+1:=by positivity
  have hF:c*(k:ℝ)≤∑ n∈Icc 1 k,f n:=hsum k (mem_Icc.mpr ⟨hk,by omega⟩)
  have hI:=ih (fun j hj=>hsum j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩))
  let F:=∑ n∈Icc 1 k,f n
  have hdiff:c/((k:ℝ)+1)≤F/(k:ℝ)-F/((k:ℝ)+1):=by
    have H:=mul_le_mul_of_nonneg_right hF (show 0≤1/((k:ℝ)*((k:ℝ)+1)) by positivity)
    change c*(k:ℝ)*(1/((k:ℝ)*((k:ℝ)+1)))≤F*(1/((k:ℝ)*((k:ℝ)+1))) at H
    field_simp [hkr.ne',hkR.ne'] at H ⊢
    nlinarith
  have hlog: (log ((k:ℝ)+1)-log (k:ℝ))/2≤1/((k:ℝ)+1):=by
    have H:=log_le_sub_one_of_pos (show 0<((k:ℝ)+1)/(k:ℝ) by positivity)
    rw [log_div hkR.ne' hkr.ne'] at H
    have h1:(1:ℝ)≤k:=by exact_mod_cast hk1
    have he:((k:ℝ)+1)/(k:ℝ)-1=1/(k:ℝ):=by field_simp [hkr.ne']; ring
    have hv:1/(k:ℝ)≤2/((k:ℝ)+1):=by
      apply (div_le_div_iff₀ hkr hkR).mpr
      linarith
    rw [he] at H
    simp only [div_eq_mul_inv,one_mul] at H hv ⊢
    linarith
  have hdelta : c/2*(log ((k:ℝ)+1)-log (k:ℝ)) ≤ F/(k:ℝ)-F/((k:ℝ)+1) := by
    calc
      _ = c*((log ((k:ℝ)+1)-log (k:ℝ))/2) := by ring
      _ ≤ c*(1/((k:ℝ)+1)) := mul_le_mul_of_nonneg_left hlog hc
      _ = c/((k:ℝ)+1) := by ring
      _ ≤ _ := hdiff
  rw [sum_Ioc_succ_top hk,sum_Icc_succ_top (show 1≤k+1 by omega)]
  push_cast
  change (F+f (k+1))/((k:ℝ)+1)-(∑ n∈Icc 1 v,f n)/(v:ℝ)+c/2*(log ((k:ℝ)+1)-log (v:ℝ))≤_
  change F/(k:ℝ)-(∑ n∈Icc 1 v,f n)/(v:ℝ)+c/2*(log (k:ℝ)-log (v:ℝ))≤∑ n∈Ioc v k,f n/(n:ℝ) at hI
  rw [add_div]
  linarith

theorem shell_harmonic_lower (f:ℕ→ℝ) {v u:ℕ} (hv:1≤v) (hvu:v≤u)
    {c C:ℝ} (hc:0≤c) (hf:∀ a,0≤f a)
    (hsum:∀k∈Icc v u,c*(k:ℝ)≤∑ n∈Icc 1 k,f n)
    (hupper:(∑ n∈Icc 1 v,f n)≤C*(v:ℝ)) :
    c/2*(log (u:ℝ)-log (v:ℝ))-C≤∑ n∈Ioc v u,f n/(n:ℝ) := by
  have H:=shell_harmonic_lower_strong f hv hvu hc hf hsum
  have hV:0<(v:ℝ):=by exact_mod_cast (show 0<v by omega)
  have hneg:(∑ n∈Icc 1 v,f n)/(v:ℝ)≤C:=(div_le_iff₀ hV).mpr hupper
  have hpos:0≤(∑ n∈Icc 1 u,f n)/(u:ℝ):=div_nonneg (sum_nonneg (fun a _=>hf a)) (by positivity)
  linarith
#print axioms shell_harmonic_lower
end ErdosSarkozySharp
