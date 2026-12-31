module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import problems.erdos_0983.lean.Parameters
public import problems.erdos_0983.lean.PrimeBand

@[expose] public section

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

noncomputable def phaseScale (n : ℕ) (S : ℝ) : ℝ :=
  max (S/log (S/L n)) (4*S/log S)

theorem phase_S_atTop {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) : Tendsto S atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro A
  filter_upwards [L_tendsto.eventually_ge_atTop 1,
    hSL.eventually_ge_atTop (max A 0)] with n hL hS
  have h := (le_div_iff₀ (show 0<L n by linarith)).mp hS
  have H := mul_le_mul_of_nonneg_left hL (le_max_right A 0)
  linarith [le_max_left A (0:ℝ)]

theorem phaseScale_atTop {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    Tendsto (fun n => phaseScale n (S n)) atTop atTop := by
  have hS := phase_S_atTop hSL
  refine tendsto_atTop.mpr ?_
  intro M
  filter_upwards [hS.eventually_ge_atTop (max 2 (M^2+1))] with n hn
  have hs : 1 < S n := by linarith [le_max_left (2:ℝ) (M^2+1)]
  have hs0 : 0 < S n := by linarith
  have hlog := Real.log_pos hs
  have H0 := Real.log_le_rpow_div hs0.le (show 0<(1/2:ℝ) by norm_num)
  rw [← Real.sqrt_eq_rpow] at H0
  have H : log (S n) ≤ 2*sqrt (S n) := by linarith
  have J : M ≤ sqrt (S n) := by
    by_cases hm : 0 ≤ M
    · exact (Real.le_sqrt hm hs0.le).mpr (by linarith [le_max_right (2:ℝ) (M^2+1)])
    · linarith [sqrt_nonneg (S n)]
  have K : sqrt (S n) ≤ 4*S n/log (S n) := by
    apply (le_div_iff₀ hlog).mpr
    nlinarith [mul_le_mul_of_nonneg_left H (sqrt_nonneg (S n)),sq_sqrt hs0.le]
  exact J.trans (K.trans (le_max_right _ _))

theorem phaseScale_little {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    Tendsto (fun n => phaseScale n (S n)/S n) atTop (𝓝 0) := by
  have hS := phase_S_atTop hSL
  have h1 := (Real.tendsto_log_atTop.comp hSL).inv_tendsto_atTop
  have h2 := ((Real.tendsto_log_atTop.comp hS).inv_tendsto_atTop).const_mul 4
  have H : Tendsto (fun n => max (log (S n/L n))⁻¹ (4*(log (S n))⁻¹))
      atTop (𝓝 0) := by simpa using h1.max h2
  apply H.congr'
  filter_upwards [hS.eventually_gt_atTop 0] with n hn
  dsimp [phaseScale]
  rw [← max_div_div_right hn.le]
  congr 1 <;> field_simp

theorem phaseScale_mul_small {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0)) :
    Tendsto (fun n => S n*phaseScale n (S n)/log n) atTop (𝓝 0) := by
  have hS := phase_S_atTop hSL
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hlogS := Real.tendsto_log_atTop.comp hS
  have hlogSL := Real.tendsto_log_atTop.comp hSL
  have hL4 : Tendsto (fun n => L n^4/log n) atTop (𝓝 0) := by
    simpa [L,Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp hlog
  have H := (hL4.const_mul 4).add (hS2.const_mul 4)
  have H' : Tendsto (fun n => 4*(L n^4/log n) + 4*(S n^2/(log (S n)*log n))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using H
  apply squeeze_zero' ?_ ?_ H'
  · filter_upwards [hS.eventually_gt_atTop 0,hlogS.eventually_ge_atTop 1,
      hlogSL.eventually_ge_atTop 1,hlog.eventually_gt_atTop 0] with n hs hslog hsl hln
    simp only [Function.comp_apply] at hslog hsl hln
    exact div_nonneg (mul_nonneg hs.le (le_trans (div_nonneg hs.le (by linarith : 0 ≤ log (S n/L n))) (le_max_left _ _))) hln.le
  · filter_upwards [hS.eventually_gt_atTop 0,L_tendsto.eventually_ge_atTop 1,
      hlogS.eventually_ge_atTop 1,hlogSL.eventually_ge_atTop 1,hlog.eventually_gt_atTop 0] with n hs hL hls hlsl hln
    simp only [Function.comp_apply] at hls hlsl hln
    have hlS : 0 < log (S n) := by linarith
    have hlSL : 0 < log (S n/L n) := by linarith
    have hl : 0 < L n := by linarith
    have hnonneg : 0 ≤ L n^4/log n := by positivity
    have hsnonneg : 0 ≤ S n^2/(log (S n)*log n) := by positivity
    change S n*max (S n/log (S n/L n)) (4*S n/log (S n))/log n ≤ _
    rw [mul_max_of_nonneg _ _ hs.le,← max_div_div_right hln.le]
    apply max_le
    · by_cases hsmall : S n ≤ L n^2
      · have hb : S n/log (S n/L n) ≤ S n := (div_le_iff₀ hlSL).mpr (by nlinarith)
        have hb2 : S n^2 ≤ L n^4 := by nlinarith [mul_self_le_mul_self hs.le hsmall]
        have hb3 : S n*(S n/log (S n/L n)) ≤ L n^4 := by
          nlinarith [mul_le_mul_of_nonneg_left hb hs.le]
        have hb4 := (div_le_div_iff_of_pos_right hln).mpr hb3
        linarith
      · have ht : 2*log (L n) ≤ log (S n) := by
          have H := Real.log_le_log (show 0 < L n ^ 2 by positivity) (le_of_not_ge hsmall)
          rw [Real.log_pow] at H
          simpa using H
        have hh : log (S n) ≤ 2*log (S n/L n) := by
          rw [Real.log_div hs.ne' hl.ne']
          linarith
        have hb : S n/log (S n/L n) ≤ 4*S n/log (S n) := by
          apply (div_le_div_iff₀ hlSL hlS).mpr
          have HH := mul_le_mul_of_nonneg_left hh hs.le
          nlinarith [mul_nonneg hs.le hlSL.le]
        have hb2 := (div_le_div_iff_of_pos_right hln).mpr (mul_le_mul_of_nonneg_left hb hs.le)
        have heq : S n*(4*S n/log (S n))/log n = 4*(S n^2/(log (S n)*log n)) := by ring
        rw [heq] at hb2
        linarith
    · have heq : S n*(4*S n/log (S n))/log n = 4*(S n^2/(log (S n)*log n)) := by ring
      rw [heq]
      linarith

end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

noncomputable def phaseR (e F : ℝ) : ℕ := ⌊(1+e)*F⌋₊
noncomputable def phaseU (e F : ℝ) : ℕ := ⌊(1+e/2)*F⌋₊
noncomputable def phaseK (e S : ℝ) : ℕ := ⌊(1+e/2)*S/log S⌋₊

set_option maxHeartbeats 1500000 in
/-- All rounding margins for the phase upper-bound construction. -/
theorem phase_budgets {S : ℕ→ℝ} {e : ℝ} (he : 0<e) (he' : e<1)
    {a : ℕ} (ha : 16/e ≤ (a:ℝ))
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    ∀ᶠ n in atTop,
      let F := phaseScale n (S n)
      let r := phaseR e F
      let u := phaseU e F
      let b := r/a+1
      let j := r/2+1
      let K := phaseK e (S n)
      0<r ∧ 0<u ∧ 0<b ∧ 0<j ∧ 0<K ∧
      (r:ℝ)≤S n ∧ (u:ℝ)≤S n ∧ (b:ℝ)≤S n ∧ (j:ℝ)≤S n ∧ (K:ℝ)≤S n ∧
      u+a+b≤r ∧ r<a*b ∧ j+2*K≤r ∧ r+1≤2*j ∧ K+1≤r ∧
      (r:ℝ)≤2*F ∧ (j:ℝ)≤2*F ∧ (K:ℝ)≤F := by
  let F := fun n => phaseScale n (S n)
  have hFt : Tendsto F atTop atTop := phaseScale_atTop hSL
  have hSt := phase_S_atTop hSL
  have hlogS := Real.tendsto_log_atTop.comp hSt
  have hL := phaseScale_little hSL
  have hhalf : ∀ᶠ n in atTop, F n/S n < 1/2 := hL.eventually (gt_mem_nhds (by norm_num))
  have haR : (16:ℝ) ≤ e*(a:ℝ) := by
    have H := (div_le_iff₀ he).mp ha
    nlinarith
  have ha2R : (2:ℝ) ≤ a := by
    nlinarith [mul_nonneg (show 0≤1-e by linarith) ((Nat.cast_nonneg a : (0:ℝ)≤a))]
  have ha2 : 2 ≤ a := by exact_mod_cast ha2R
  have ha0 : 0 < a := by omega
  filter_upwards [hFt.eventually_ge_atTop (max 4 (16*((a:ℝ)+4)/e)),
    hSt.eventually_ge_atTop 16,hhalf,hlogS.eventually_ge_atTop 1] with n hFn hSn hratio hlog
  let r := phaseR e (F n)
  let u := phaseU e (F n)
  let b := r/a+1
  let j := r/2+1
  let K := phaseK e (S n)
  have hF4 : 4 ≤ F n := (le_max_left _ _).trans hFn
  have hFbig : 16*((a:ℝ)+4) ≤ e*F n := by
    have H := (div_le_iff₀ he).mp ((le_max_right _ _).trans hFn)
    nlinarith
  have hFpos : 0 < F n := by linarith
  have hSpos : 0 < S n := by linarith
  have hFS : 2*F n ≤ S n := by
    have H := (div_lt_iff₀ hSpos).mp hratio
    linarith
  change 1 ≤ log (S n) at hlog
  have hlogpos : 0 < log (S n) := by linarith
  have hFbound : 4*S n/log (S n) ≤ F n := le_max_right _ _
  have hFbound' : 4*(S n/log (S n)) ≤ F n := by
    calc
      _ = 4*S n/log (S n) := by ring
      _ ≤ _ := hFbound
  have hSlog : 1 ≤ S n/log (S n) := by
    apply (le_div_iff₀ hlogpos).mpr
    linarith [Real.log_le_sub_one_of_pos hSpos]
  have hrup : (r:ℝ) ≤ (1+e)*F n := Nat.floor_le (by positivity)
  have hrlo : (1+e)*F n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have huup : (u:ℝ) ≤ (1+e/2)*F n := Nat.floor_le (by positivity)
  have hulo : (1+e/2)*F n < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have hKup : (K:ℝ) ≤ (1+e/2)*S n/log (S n) := Nat.floor_le (by positivity)
  have hKlo : (1+e/2)*S n/log (S n) < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hrup2 : (r:ℝ) ≤ 2*F n := by nlinarith [mul_nonneg (show 0≤1-e by linarith) hFpos.le]
  have hrlo2 : F n - 1 < (r:ℝ) := by nlinarith [mul_nonneg he.le hFpos.le]
  have hupos : 0<u := by
    have H : (0:ℝ)<u := by nlinarith [mul_nonneg he.le hFpos.le]
    exact_mod_cast H
  have hrpos : 0<r := by
    have H : (0:ℝ)<r := by linarith
    exact_mod_cast H
  have hKpos : 0<K := by
    have H : 1 ≤ (1+e/2)*S n/log (S n) := by
      rw [mul_div_assoc]
      nlinarith [mul_nonneg he.le (show 0≤S n/log (S n) by positivity)]
    have HH : (0:ℝ)<K := by linarith
    exact_mod_cast HH
  have hbpos : 0<b := Nat.succ_pos _
  have hjpos : 0<j := Nat.succ_pos _
  have hrab : r<a*b := by
    dsimp [b]
    exact Nat.lt_mul_div_succ r ha0
  have habupN : a*(b-1)≤r := by
    dsimp [b]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self r a
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hbpos
  have hbup : (a:ℝ)*((b:ℝ)-1) ≤ r := by
    have H : ((a*(b-1):ℕ):ℝ)≤r := by exact_mod_cast habupN
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1≤b from hbpos),Nat.cast_one] using H
  have hbmargin : (b:ℝ)≤ e*F n/8+1 := by
    have H : (r:ℝ)/(a:ℝ) ≤ e*F n/8 := by
      apply (div_le_iff₀ (by exact_mod_cast ha0 : (0:ℝ)<a)).mpr
      have H' := mul_le_mul_of_nonneg_right haR hFpos.le
      nlinarith only [H',hrup2]
    have H' := (le_div_iff₀ (by exact_mod_cast ha0 : (0:ℝ)<a)).mpr (show ((b:ℝ)-1)*a≤r by nlinarith only [hbup])
    linarith only [H,H']
  have hJupN : 2*(j-1)≤r := by
    dsimp [j]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self r 2
  have hJup : 2*((j:ℝ)-1)≤r := by
    have H : ((2*(j-1):ℕ):ℝ)≤r := by exact_mod_cast hJupN
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1≤j from hjpos),Nat.cast_one,Nat.cast_ofNat] using H
  have hj2 : r+1≤2*j := by
    dsimp [j]
    omega
  have hKquarter : (K:ℝ) ≤ (1+e/2)*F n/4 := by
    rw [mul_div_assoc] at hKup
    nlinarith only [hKup,mul_le_mul_of_nonneg_left hFbound' (show 0≤1+e/2 by linarith)]
  have hKbudget : j+2*K≤r := by
    have H : (j:ℝ)+2*K≤r := by
      nlinarith only [hJup,hKquarter,hrlo,hFbig,(Nat.cast_nonneg a : (0:ℝ)≤a)]
    exact_mod_cast H
  have huab : u+a+b≤r := by
    have H : (u:ℝ)+a+b≤r := by linarith only [huup,hbmargin,hrlo,hFbig,(Nat.cast_nonneg a : (0:ℝ)≤a)]
    exact_mod_cast H
  have hkbudget : K+1≤r := by omega
  have hu2 : (u:ℝ)≤2*F n := by nlinarith only [huup,mul_nonneg (show 0≤1-e/2 by linarith) hFpos.le]
  have hb2 : (b:ℝ)≤2*F n := by nlinarith only [hbmargin,hF4,mul_nonneg (show 0≤1-e by linarith) hFpos.le]
  have hjup : (j:ℝ)≤2*F n := by linarith
  have hk2 : (K:ℝ)≤F n := by nlinarith only [hKquarter,hFpos,mul_nonneg (show 0≤1-e/2 by linarith) hFpos.le]
  exact ⟨hrpos,hupos,hbpos,hjpos,hKpos,hrup2.trans hFS,hu2.trans hFS,hb2.trans hFS,
    hjup.trans hFS,hk2.trans (by linarith),huab,hrab,hKbudget,hj2,hkbudget,hrup2,hjup,hk2⟩

end Erdos983Intermediate.Param
namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

theorem phaseScale_prime_budget {S : ℕ→ℝ} {e : ℝ} (he : 0<e) (he' : e<1)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, phaseR e (phaseScale n (S n)) ≤ n.primeCounting := by
  have hSm := phaseScale_mul_small hSL hS2
  have hFt := phaseScale_atTop hSL
  have hSt := phase_S_atTop hSL
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hlog2 : Tendsto (fun n:ℕ => log (n:ℝ)^2/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hSm.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    hlog2.eventually (gt_mem_nhds (show (0:ℝ)<9/10 by norm_num)),
    hFt.eventually_ge_atTop 1,hSt.eventually_ge_atTop 1,hlog.eventually_gt_atTop 0,
    pnt_tenth_bounds,eventually_ge_atTop (1:ℕ)] with n hSF hlog2 hF hS hln hP hn
  change 0<log (n:ℝ) at hln
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have H := (div_lt_iff₀ hln).mp hSF
  have hFlog : 2*phaseScale n (S n) ≤ log n := by
    nlinarith only [H,mul_le_mul_of_nonneg_right hS (show 0≤phaseScale n (S n) by linarith)]
  have HP := (div_lt_iff₀ hnR).mp hlog2
  have hπ : log (n:ℝ) ≤ n.primeCounting := by
    apply (le_of_mul_le_mul_right _ hln)
    nlinarith only [HP,hP.1]
  have hrup : (phaseR e (phaseScale n (S n)):ℝ) ≤ (1+e)*phaseScale n (S n) := Nat.floor_le (by positivity)
  have hr : (phaseR e (phaseScale n (S n)):ℝ) ≤ (n.primeCounting:ℝ) := by
    nlinarith only [hrup,hFlog,hπ,mul_nonneg (show 0≤1-e by linarith) (show 0≤phaseScale n (S n) by linarith)]
  exact_mod_cast hr

end Erdos983Intermediate.Param
namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

theorem phase_S_div_log_atTop {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    Tendsto (fun n => S n/log (S n)) atTop atTop := by
  have hS := phase_S_atTop hSL
  refine tendsto_atTop.mpr ?_
  intro M
  filter_upwards [hS.eventually_ge_atTop (max 2 ((2*M)^2+1))] with n hn
  have hs : 1 < S n := by linarith [le_max_left (2:ℝ) ((2*M)^2+1)]
  have hs0 : 0 < S n := by linarith
  have hlog := Real.log_pos hs
  have H0 := Real.log_le_rpow_div hs0.le (show 0<(1/2:ℝ) by norm_num)
  rw [← Real.sqrt_eq_rpow] at H0
  have H : log (S n) ≤ 2*sqrt (S n) := by linarith
  have J : 2*M ≤ sqrt (S n) := by
    by_cases hm : 0 ≤ M
    · exact (Real.le_sqrt (by linarith) hs0.le).mpr
        (by linarith [le_max_right (2:ℝ) ((2*M)^2+1)])
    · linarith [sqrt_nonneg (S n)]
  have K : sqrt (S n)/2 ≤ S n/log (S n) := by
    apply (le_div_iff₀ hlog).mpr
    nlinarith [mul_le_mul_of_nonneg_left H (sqrt_nonneg (S n)),sq_sqrt hs0.le]
  linarith

theorem phase_R_atTop {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    Tendsto (fun n => S n/log (S n/L n)) atTop atTop := by
  have hS := phase_S_atTop hSL
  have hSlog := phase_S_div_log_atTop hSL
  have hlogSL := Real.tendsto_log_atTop.comp hSL
  refine tendsto_atTop.mpr ?_
  intro M
  filter_upwards [hS.eventually_gt_atTop 1,L_tendsto.eventually_ge_atTop 1,
    hSlog.eventually_ge_atTop M,hlogSL.eventually_ge_atTop 1] with n hs hL hM hls
  have hs0 : 0<S n := by linarith
  have hL0 : 0<L n := by linarith
  change 1≤log (S n/L n) at hls
  have hlog : log (S n/L n) ≤ log (S n) := by
    rw [Real.log_div hs0.ne' hL0.ne']
    linarith [Real.log_nonneg hL]
  have H := (div_le_div_iff₀ (Real.log_pos hs) (show 0<log (S n/L n) by linarith)).mpr
    (mul_le_mul_of_nonneg_left hlog hs0.le)
  exact hM.trans H

theorem phase_S_div_log_n_small {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0)) :
    Tendsto (fun n => S n/log n) atTop (𝓝 0) := by
  have hSF := phaseScale_mul_small hSL hS2
  have hFt := phaseScale_atTop hSL
  have hSt := phase_S_atTop hSL
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply squeeze_zero' ?_ ?_ hSF
  · filter_upwards [hlog.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0] with n hln hs
    exact div_nonneg hs.le hln.le
  · filter_upwards [hlog.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0,hFt.eventually_ge_atTop 1] with n hln hs hf
    apply (div_le_div_iff_of_pos_right (show 0<log (n:ℝ) from hln)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hf hs.le]

theorem phase_S_ge_four_L {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop) :
    ∀ᶠ n in atTop, 4*L n≤S n := by
  filter_upwards [L_tendsto.eventually_gt_atTop 0,hSL.eventually_ge_atTop 4] with n hl h
  exact (le_div_iff₀ hl).mp h

theorem phase_S_rpow_bound {S : ℕ→ℝ}
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => S n^2/(log (S n)*log n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, S n ≤ (log (n:ℝ))^(3/5:ℝ) := by
  have hSt := phase_S_atTop hSL
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hpow := (tendsto_rpow_atTop (show 0<(1/6:ℝ) by norm_num)).comp hSt
  filter_upwards [hS2.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    hSt.eventually_gt_atTop 1,hlog.eventually_gt_atTop 0,hpow.eventually_ge_atTop 6] with n h hs hl hp
  have hs0 : 0<S n := by linarith
  change 0<log (n:ℝ) at hl
  change 6 ≤ S n^(1/6:ℝ) at hp
  have hls := Real.log_pos hs
  have hs13 : log (S n) ≤ S n^(1/3:ℝ) := by
    have H := Real.log_le_rpow_div hs0.le (show 0<(1/6:ℝ) by norm_num)
    have J := mul_le_mul_of_nonneg_right hp (show 0≤S n^(1/6:ℝ) by positivity)
    rw [← Real.rpow_add hs0] at J
    norm_num at J
    linarith
  have H := (div_lt_iff₀ (mul_pos hls hl)).mp h
  have H' := mul_le_mul_of_nonneg_right hs13 hl.le
  have H'' : S n^(5/3:ℝ) * S n^(1/3:ℝ) ≤ log (n:ℝ)*S n^(1/3:ℝ) := by
    rw [← Real.rpow_add hs0]
    norm_num
    nlinarith only [H,H']
  have hb : S n^(5/3:ℝ) ≤ log (n:ℝ) :=
    le_of_mul_le_mul_right H'' (Real.rpow_pos_of_pos hs0 _)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hs0.le _) hb (show 0≤(3/5:ℝ) by norm_num)
  rw [← Real.rpow_mul hs0.le] at h
  norm_num at h
  exact h

end Erdos983Intermediate.Param
