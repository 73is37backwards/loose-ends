module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationCore
public import problems.erdos_sarkozy_divisor_constant.lean.DilationMertens
public import problems.erdos_sarkozy_divisor_constant.lean.PositivePublished
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

noncomputable def dilationLaplace (β lam s:ℝ) (n p:ℕ) : ℝ :=
  exp (-s*ampLog n.primesLE (dilationWeight β lam n) p)

theorem dilation_laplace_unit {β lam s:ℝ} (hlam:0<lam) (hs:0<s) {n p:ℕ}
    (hp:p∈n.primesLE) : 0≤dilationLaplace β lam s n p ∧ dilationLaplace β lam s n p≤1 := by
  have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have hw:0≤dilationWeight β lam n p:=by
    unfold dilationWeight
    exact le_min (by norm_num) (div_nonneg (mul_nonneg hlam.le (exp_pos _).le) (by linarith))
  have hg:1≤1+((p:ℝ)-1)*dilationWeight β lam n p:=by nlinarith
  unfold dilationLaplace ampLog
  rw [ite_eq_left hp]
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg hg))⟩

theorem dilation_laplace_pointwise {β lam s:ℝ} (hlam:0<lam) (hs:0<s) {n p:ℕ}
    (hp:p∈n.primesLE) :
    dilationLaplace β lam s n p ≤
      exp (s*log (2/lam))*exp (-(β*s)*(ell n-ell p))+exp (-s*log (p:ℝ)) := by
  have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have hp0:0<(p:ℝ):=by linarith
  let z:=lam*exp (β*(ell n-ell p))/(p:ℝ)
  have he: dilationWeight β lam n p=min 1 z:=rfl
  unfold dilationLaplace ampLog
  rw [ite_eq_left hp,he]
  by_cases hz:z≤1
  · rw [min_eq_right hz]
    have hG:lam/2*exp (β*(ell n-ell p))≤1+((p:ℝ)-1)*z := by
      have hh:lam/2*exp (β*(ell n-ell p))≤((p:ℝ)-1)*z := by
        dsimp [z]
        rw [←mul_div_assoc]
        apply (le_div_iff₀ hp0).mpr
        have hprod:=mul_nonneg (show 0≤(p:ℝ)-2 by linarith)
          (mul_nonneg hlam.le (exp_pos (β*(ell n-ell p))).le)
        nlinarith only [hprod]
      linarith
    have hl := log_le_log (by positivity : 0<lam/2*exp (β*(ell n-ell p))) hG
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hl
    have hlog : log (lam/2) = -log (2/lam) := by
      rw [log_div hlam.ne' (by norm_num),log_div (by norm_num) hlam.ne']
      ring
    rw [hlog] at hl
    have H : exp (-s*log (1+((p:ℝ)-1)*z))≤
        exp (s*log (2/lam))*exp (-(β*s)*(ell n-ell p)) := by
      rw [←exp_add,exp_le_exp]
      have h := mul_le_mul_of_nonpos_left hl (show -s≤0 by linarith)
      nlinarith only [h]
    linarith [exp_pos (-s*log (p:ℝ))]
  · rw [min_eq_left (le_of_not_ge hz)]
    have heq : 1+((p:ℝ)-1)*1=(p:ℝ) := by ring
    rw [heq]
    linarith [mul_pos (exp_pos (s*log (2/lam))) (exp_pos (-(β*s)*(ell n-ell p)))]

theorem dilation_euler_uniform (hm:PublishedMertens) {β lam:ℝ} (hβ:0<β) (hlam:0<lam) :
    ∃ C₁ C₂:ℝ,0≤C₁ ∧ 0≤C₂ ∧ ∀ {s:ℝ},0<s→s≤1→∀ n:ℕ,3≤n→
    log (∏ p∈n.primesLE,(1+dilationLaplace β lam s n p/((p:ℝ)-1))) ≤
      exp (s*log (2/lam))*(1/(β*s)+C₁)+log (1/s)+C₂+2 := by
  obtain ⟨C₁,hC₁,hR⟩:=reverse_exp_prime_sum hm
  obtain ⟨C₂,hC₂,hM⟩:=mellin_prime_sum hm
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro s hs hs1 n hn
  let P:=n.primesLE
  let z:=dilationLaplace β lam s n
  have hz:∀ p∈P,0≤z p ∧ z p≤1:=fun p hp=>dilation_laplace_unit hlam hs hp
  have hprod:=weighted_euler_exp P
    (fun p hp=>⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩) z hz
  have hg:0<∏ p∈P,(1+z p/((p:ℝ)-1)):=by
    apply prod_pos
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (hz p hp).1 (by linarith))
  have H := log_le_log hg hprod
  rw [log_exp] at H
  have hsums : ∑ p∈P,z p/(p:ℝ) ≤
      exp (s*log (2/lam))*(∑ p∈P,(1:ℝ)/p*exp (-(β*s)*(ell n-ell p)))+
      ∑ p∈P,(1:ℝ)/p*exp (-s*log (p:ℝ)) := by
    calc
      _≤ ∑ p∈P,(exp (s*log (2/lam))*exp (-(β*s)*(ell n-ell p))+exp (-s*log (p:ℝ)))/(p:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_right (dilation_laplace_pointwise hlam hs hp) (by positivity)
      _= _:=by
        rw [mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro p hp
        ring
  have hR' := hR n hn (β*s) (mul_pos hβ hs)
  have hM' := hM n hn s hs hs1
  have hscaled:=mul_le_mul_of_nonneg_left hR' (exp_pos (s*log (2/lam))).le
  change log (∏ p∈P,(1+z p/((p:ℝ)-1)))≤_
  linarith only [H,hsums,hscaled,hM']

theorem dilation_euler_small (hm:PublishedMertens) {β lam K:ℝ} (hβ:0<β) (hlam:0<lam)
    (_hlam1:lam≤1) (hK:1/β<K) :
    ∃ s₀>0, ∀ {s:ℝ},0<s→s≤s₀→∀ n:ℕ,2≤n→
      log (∏ p∈n.primesLE,(1+exp (-s*ampLog n.primesLE (dilationWeight β lam n) p)/((p:ℝ)-1))) ≤ K/s := by
  obtain ⟨C₁,C₂,hC₁,hC₂,hB⟩:=dilation_euler_uniform hm hβ hlam
  let F : ℝ→ℝ:=fun s=>exp (s*log (2/lam))*(1/β+s*C₁)-s*log s+s*(C₂+2)
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hF0 : F 0=1/β := by simp [F]
  have hgap:0<K-1/β:=sub_pos.mpr hK
  obtain ⟨η,hη,hδ⟩:=Metric.continuousAt_iff.mp (hF.continuousAt (x:=0)) (K-1/β) hgap
  have hK0:0<K:=(by positivity : 0<1/β).trans hK
  let s₀:=min 1 (min (η/2) K)
  have hs₀:0<s₀:=lt_min (by norm_num) (lt_min (by positivity) hK0)
  refine ⟨s₀,hs₀,?_⟩
  intro s hs hs0 n hn
  have hs1:s≤1:=hs0.trans (min_le_left _ _)
  have hseta:s<η:=by
    have h := hs0.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hsK:s≤K:=hs0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFlt:F s<K:=by
    have h:=hδ (show dist s 0<η by rw [Real.dist_eq,sub_zero,abs_of_pos hs]; exact hseta)
    rw [Real.dist_eq,hF0] at h
    linarith [(abs_lt.mp h).2]
  change log (∏ p∈n.primesLE,(1+dilationLaplace β lam s n p/((p:ℝ)-1)))≤K/s
  by_cases h3:3≤n
  · have H:=hB hs hs1 n h3
    have hmul:=mul_le_mul_of_nonneg_left H hs.le
    have he : s*(exp (s*log (2/lam))*(1/(β*s)+C₁)+log (1/s)+C₂+2)=F s := by
      unfold F
      simp only [one_div,log_inv]
      field_simp [hs.ne',hβ.ne']
      ring
    rw [he] at hmul
    exact (le_div_iff₀ hs).mpr (by nlinarith only [hmul,hFlt])
  · have hn2:n=2:=by omega
    subst n
    have he : (2:ℕ).primesLE={2} := by decide
    rw [he,prod_singleton]
    have hp : 2∈(2:ℕ).primesLE:=Nat.mem_primesLE.mpr ⟨le_rfl,Nat.prime_two⟩
    have hz:=dilation_laplace_unit (β:=β) hlam hs hp
    norm_num
    have H:=log_le_log (add_pos_of_pos_of_nonneg one_pos hz.1) (show 1+dilationLaplace β lam s 2 2≤2 by linarith)
    have hlog:log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact H.trans (hlog.trans ((le_div_iff₀ hs).mpr (by simpa using hsK)))

#print axioms dilation_euler_small
end ErdosSarkozySharp
