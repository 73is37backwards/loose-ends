module
public import problems.erdos_sarkozy_divisor_constant.lean.SameCutoffSummatory
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Abel summation with a linear upper bound, restricted to the shell. -/
theorem shell_harmonic_strong (f:ℕ→ℝ) {v u:ℕ} (hv:1≤v) (hvu:v≤u)
    {C:ℝ} (hC:0≤C) (hf:∀ a,0≤f a)
    (hsum:∀k∈Icc v u,(∑ n∈Icc 1 k,f n)≤C*(k:ℝ)) :
    (∑ n∈Ioc v u,f n/(n:ℝ))≤(∑ n∈Icc 1 u,f n)/(u:ℝ)+C*(log (u:ℝ)-log (v:ℝ)) := by
  revert hsum
  refine Nat.le_induction ?_ ?_ u hvu
  · intro _
    simp only [Ioc_self,sum_empty,sub_self,mul_zero,add_zero]
    exact div_nonneg (sum_nonneg (fun a _=>hf a)) (by positivity)
  intro k hk ih hsum
  have hk1:1≤k:=hv.trans hk
  have hkr:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hkR:0<(k:ℝ)+1:=by positivity
  have hF:∑ n∈Icc 1 k,f n≤C*(k:ℝ):=hsum k (mem_Icc.mpr ⟨hk,by omega⟩)
  have hI:=ih (fun j hj=>hsum j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.le_succ _)⟩))
  let F:=∑ n∈Icc 1 k,f n
  have hdiff:F/(k:ℝ)-F/((k:ℝ)+1)≤C/((k:ℝ)+1):=by
    have H:=mul_le_mul_of_nonneg_right hF (show 0≤1/((k:ℝ)*((k:ℝ)+1)) by positivity)
    change F*(1/((k:ℝ)*((k:ℝ)+1)))≤C*(k:ℝ)*(1/((k:ℝ)*((k:ℝ)+1))) at H
    field_simp [hkr.ne',hkR.ne'] at H ⊢
    nlinarith
  have hlog:1/((k:ℝ)+1)≤log ((k:ℝ)+1)-log (k:ℝ):=by
    have H:=one_sub_inv_le_log_of_pos (show 0<((k:ℝ)+1)/(k:ℝ) by positivity)
    rw [log_div hkR.ne' hkr.ne'] at H
    have he:1-(((k:ℝ)+1)/(k:ℝ))⁻¹=1/((k:ℝ)+1):=by
      field_simp [hkr.ne',hkR.ne']
      ring
    rwa [he] at H
  have hdelta:=hdiff.trans (show C/((k:ℝ)+1)≤C*(log ((k:ℝ)+1)-log (k:ℝ)) from by simpa only [div_eq_mul_inv,one_div,one_mul] using mul_le_mul_of_nonneg_left hlog hC)
  rw [sum_Ioc_succ_top hk,sum_Icc_succ_top (show 1≤k+1 by omega)]
  push_cast
  change _≤(F+f (k+1))/((k:ℝ)+1)+C*(log ((k:ℝ)+1)-log (v:ℝ))
  change (∑ n∈Ioc v k,f n/(n:ℝ))≤F/(k:ℝ)+C*(log (k:ℝ)-log (v:ℝ)) at hI
  calc
    _≤ F/(k:ℝ)+C*(log (k:ℝ)-log (v:ℝ))+f (k+1)/((k:ℝ)+1):=add_le_add_left hI _
    _≤_:=by rw [add_div]; linarith

theorem shell_harmonic (f:ℕ→ℝ) {v u:ℕ} (hv:1≤v) (hvu:v≤u)
    {C:ℝ} (hC:0≤C) (hf:∀ a,0≤f a)
    (hsum:∀k∈Icc v u,(∑ n∈Icc 1 k,f n)≤C*(k:ℝ)) :
    (∑ n∈Ioc v u,f n/(n:ℝ))≤C*(1+log (u:ℝ)-log (v:ℝ)) := by
  have H:=shell_harmonic_strong f hv hvu hC hf hsum
  have hu:0<(u:ℝ):=by exact_mod_cast (show 0<u by omega)
  have hF: (∑ n∈Icc 1 u,f n)/(u:ℝ)≤C:=(div_le_iff₀ hu).mpr (hsum u (mem_Icc.mpr ⟨hvu,le_rfl⟩))
  linarith
#print axioms shell_harmonic
end ErdosSarkozySharp
