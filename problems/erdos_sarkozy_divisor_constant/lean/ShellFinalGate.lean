module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellGroupGate
public import problems.erdos_sarkozy_divisor_constant.lean.ShellScalar
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

theorem D_pos_of_H_pos {A:Set ℕ}{n:ℕ} (h:0<H A n) : 0<D A n := by
  classical
  have hB : ((Icc 1 n).filter (·∈A)).Nonempty := by
    by_contra! hE
    have H0:H A n=0:=by unfold H; rw [hE,sum_empty]
    exact (ne_of_gt h) H0
  obtain ⟨a,ha⟩:=hB
  exact D_pos_of_member (mem_filter.mp ha).2 (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp ha).1).2

theorem far_shell_log_gate (A:Set ℕ) {n:ℕ}(hn:9≤n) {β lam s K C:ℝ}
    (hs:0<s) (hC:0<C)
    (hbudget:∀ y:ℕ,3≤y→
      (∀p∈y.primesLE,0≤dilationWeight β lam y p∧dilationWeight β lam y p≤1) ∧
      (∑p∈y.primesLE,log (p:ℝ)*dilationWeight β lam y p)≤log (y:ℝ)/4)
    (hE:∀ {N y:ℕ},3≤y→y≤N→
      (∏p∈N.primesLE,(1+exp (-s*ampLog y.primesLE (dilationWeight β lam y) p)/((p:ℝ)-1)))≤C*exp (K/s)*(log (N:ℝ)/log (y:ℝ)))
    (hH:0<H A n.sqrt) :
    log (H A n.sqrt)-log 8+(log (H A n.sqrt)-log 2-(log C+K/s))/s≤log (D A n:ℝ) := by
  let x:=n.sqrt
  have hx3:3≤x:=Nat.le_sqrt'.mpr (by omega)
  have hx1:1<x:=by omega
  have hxpos : (0:ℝ)<x:=by exact_mod_cast (show 0<x by omega)
  have hnpos : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hxsq : x^2≤n:=Nat.sqrt_le' _
  have hxx : x<n := by nlinarith
  have hlogx : 0<log (x:ℝ):=log_pos (by exact_mod_cast hx1)
  have hlogn : 2*log (x:ℝ)≤log (n:ℝ) := by
    have H:=log_le_log (show 0<(x:ℝ)^2 by positivity) (by exact_mod_cast hxsq : (x:ℝ)^2≤n)
    rw [log_pow] at H; simpa using H
  obtain ⟨hw,hb⟩:=hbudget x hx3
  have hc : ∑p∈x.primesLE,log (p:ℝ)*dilationWeight β lam x p≤(log (n:ℝ)-log (x:ℝ))/2 := by linarith
  have he := hE (N:=x) hx3 le_rfl
  rw [div_self hlogx.ne',mul_one] at he
  have he' : (∏p∈x.primesLE,(1+exp (-s*ampLog x.primesLE (dilationWeight β lam x) p)/((p:ℝ)-1)))≤exp (log C+K/s) := by
    rw [exp_add,exp_log hC]; exact he
  exact dilation_log_gate (A:=A) (C:=log C+K/s) x.primesLE (dilationWeight β lam x)
    (fun p hp=>(Nat.mem_primesLE.mp hp).2) hw hx1 hxx hc hs hH he'

theorem shell_log_bound_unconditional {K:ℝ} (hK:1<K) :
    ∃ B s₀:ℝ,0<s₀ ∧ ShellLogBound B K s₀ := by
  have hK0:0<K:=by linarith
  obtain ⟨β,hβlo,hβ1⟩:=exists_between ((div_lt_one hK0).mpr hK)
  have hβ:0<β:=(by positivity : 0<1/K).trans hβlo
  have hKβ:1/β<K:=(div_lt_iff₀ hβ).mpr (by
    have H := (div_lt_iff₀ hK0).mp hβlo; nlinarith)
  obtain ⟨lam,hlam,hlam1,hbudget⟩:=shell_budget publishedMertens_proved hβ1
  obtain ⟨C,hC,s₁,hs₁,hmean⟩:=shell_inverse_mean publishedMertens_proved hβ hlam hlam1 hKβ
  obtain ⟨E,hE,s₂,hs₂,heuler⟩:=shell_euler publishedMertens_proved hβ hlam hlam1 hKβ
  let B:=max (log (2*exp 1*C)) (log E)
  let s₀:=min s₁ s₂
  have hs₀:0<s₀:=lt_min hs₁ hs₂
  refine ⟨B,s₀,hs₀,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℕ)] with n hn
  intro A hH s hs hss
  have hHpos:0<H A n:=by linarith [exp_pos (2:ℝ)]
  have hcnt:0<(shellCount n:ℝ):=by exact_mod_cast (show 0<shellCount n by unfold shellCount;omega)
  let M:=H A n/(2*(shellCount n:ℝ))
  have hM:0<M:=by dsimp [M];positivity
  have hbig:exp 2+(shellCount n:ℝ)*M<H A n := by
    have H : (shellCount n:ℝ)*M=H A n/2 := by dsimp [M];field_simp
    rw [H];linarith
  have hLogM:log M=log (H A n)-log (2*(shellCount n:ℝ)) := log_div hHpos.ne' (by positivity)
  have htransfer {F b:ℝ} (hF:M<F) (hb:b≤B)
      (hG:log F-log 8+(log F-log 2-(b+K/s))/s≤log (D A n:ℝ)) :
      log M-log 8+(log M-log 2-(B+K/s))/s≤log (D A n:ℝ) := by
    have hlog := (log_le_log hM hF.le)
    have hdiv : (log M-log 2-(B+K/s))/s≤(log F-log 2-(b+K/s))/s := by
      apply div_le_div_of_nonneg_right _ hs.le
      linarith
    linarith
  refine ⟨D_pos_of_H_pos hHpos,?_⟩
  rw [←hLogM]
  obtain hfar | ⟨j,hj,hsh⟩ := shell_harmonic_pigeonhole A (show 0<n by omega) hM.le hbig
  · apply htransfer hfar (le_max_right _ _)
    exact far_shell_log_gate A hn hs hE hbudget (heuler hs (hss.trans (min_le_right _ _))) (hM.trans hfar)
  · have hr:2≤(2:ℕ)^j := by simpa using Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) hj
    apply htransfer hsh (le_max_left _ _)
    exact dyadic_shell_log_gate A hr hs hC hbudget (hmean hs (hss.trans (min_le_left _ _))) (hM.trans hsh)

#print axioms D_pos_of_H_pos
#print axioms far_shell_log_gate
#print axioms shell_log_bound_unconditional
end ErdosSarkozySharp
