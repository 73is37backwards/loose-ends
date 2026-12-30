module
public import problems.erdos_0983.lean.phase.Limits
public import problems.erdos_0983.lean.growth.LowerScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The factor-count mechanism alone works throughout the critical window. -/
theorem harmonic_lower_eventual (S : ℕ→ℝ) (k : ℕ→ℕ)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hcap : ∀ᶠ n in atTop, S n≤(X n)^(3/5:ℝ))
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (htEq : ∀ᶠ n : ℕ in atTop, (excess n (k n):ℝ)=(n:ℝ)*exp (-S n))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, (1/2:ℝ)*(S n/log (S n/L n)) < (f (k n) n:ℝ) := by
  let m := fun n => ⌊(1/2:ℝ)*(S n/log (S n/L n))⌋₊
  have hSL' : Tendsto (fun n => S n/Param.L n) atTop atTop := hSL
  have hS := Param.phase_S_atTop hSL'
  have hR := Param.phase_R_atTop hSL'
  have hm2 : ∀ᶠ n in atTop, 2≤m n := by
    have H := hR.const_mul_atTop (show 0<(1/2:ℝ) by norm_num)
    filter_upwards [H.eventually_ge_atTop 2] with n hn
    apply Nat.le_floor
    exact hn
  have hmUpper : ∀ᶠ n in atTop, (m n:ℝ)≤(1/2:ℝ)*(S n/log (S n/L n)) := by
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    exact Nat.floor_le (mul_nonneg (by norm_num) hn.le)
  have hmCap : ∀ᶠ n in atTop, (m n:ℝ)≤(log n)^(3/5:ℝ) := by
    filter_upwards [hcap,hmUpper,hS.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hSL).eventually_ge_atTop 1] with n hSb hmU hSn hlog
    have hlog' : 1≤log (S n/L n) := hlog
    have hRS : S n/log (S n/L n)≤S n := div_le_self hSn.le hlog'
    have hR0 : 0≤S n/log (S n/L n) := div_nonneg hSn.le (by linarith)
    have H : (1/2:ℝ)*(S n/log (S n/L n))≤S n/log (S n/L n) := by linarith
    exact hmU.trans (H.trans (hRS.trans hSb))
  have hRate := Phase.harmonic_rate_lower (m:=m) (1/2) (1/10)
    (by norm_num) (by norm_num) (by norm_num) hS hSL'
    (by filter_upwards [hm2,hmUpper] with n hm2' hmU; exact ⟨by omega,by simpa only [Phase.R,Phase.L,L,X,show (1:ℝ)-1/2=1/2 by norm_num] using hmU⟩)
  have hTail := Param.omega_tail_phase_lower m hm2 hmCap hmert
  filter_upwards [hRate,hTail,hm2,hk,htEq] with n hrate htail hm2' hk' htEq'
  have hcnt : excess n (k n) ≤ ((Finset.Icc 1 n).filter
      (fun a => m n < a.primeFactors.card)).card := by
    have H : (excess n (k n):ℝ)≤((Finset.Icc 1 n).filter
        (fun a => m n<a.primeFactors.card)).card := by
      rw [htEq']
      exact hrate.trans (by simpa [Phase.L] using htail)
    exact_mod_cast H
  have h := lower_bound hk' (show 1≤m n by omega) hcnt
  have H : (m n:ℝ)+1≤(f (k n) n:ℝ) := by exact_mod_cast h
  exact (Nat.lt_floor_add_one ((1/2:ℝ)*(S n/log (S n/L n)))).trans_le H

#print axioms harmonic_lower_eventual
end Erdos983Intermediate.Growth

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem critical_S_cap {S : ℕ→ℝ} {C : ℝ} (hC:0<C)
    (hSt : Tendsto S atTop atTop)
    (hγ : ∀ᶠ n in atTop, S n^2≤C*X n*L n) :
    ∀ᶠ n in atTop, S n≤(X n)^(3/5:ℝ) := by
  have hp := (tendsto_rpow_atTop (show 0<(1/10:ℝ) by norm_num)).comp X_tendsto
  filter_upwards [hγ,hSt.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,
    hp.eventually_ge_atTop (10*C)] with n hγ hs hx hp
  change 10*C≤(X n)^(1/10:ℝ) at hp
  have H := Real.log_le_rpow_div hx.le (show 0<(1/10:ℝ) by norm_num)
  change L n≤(X n)^(1/10:ℝ)/(1/10:ℝ) at H
  have H' := mul_le_mul_of_nonneg_right hp (show 0≤(X n)^(1/10:ℝ) by positivity)
  rw [← Real.rpow_add hx] at H'
  norm_num at H'
  have H'' : C*L n≤(X n)^(1/5:ℝ) := by nlinarith only [H',mul_le_mul_of_nonneg_left H hC.le]
  have J := mul_le_mul_of_nonneg_right H'' hx.le
  have hsq : S n^2≤((X n)^(3/5:ℝ))^2 := by
    have hc : ((X n)^(3/5:ℝ))^2 = (X n)*(X n)^(1/5:ℝ) := by
      calc
        _ = (X n)^((3/5:ℝ)+3/5) := by rw [pow_two,←Real.rpow_add hx]
        _ = (X n)^((1:ℝ)+1/5) := by norm_num
        _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
    rw [hc]
    nlinarith only [J,hγ]
  exact le_of_sq_le_sq hsq (Real.rpow_nonneg hx.le _)

theorem critical_harmonic_log_lower {S : ℕ→ℝ} {k : ℕ→ℕ} {a gam : ℝ}
    (ha : a<1/2) (hgam:0<gam)
    (hSL : Tendsto (fun n=>S n/L n) atTop atTop)
    (hcap : ∀ᶠ n in atTop, S n≤(X n)^(3/5:ℝ))
    (hγ : ∀ᶠ n in atTop, gam*X n*L n≤S n^2)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n)
    (htEq : ∀ᶠ n : ℕ in atTop, (excess n (k n):ℝ)=(n:ℝ)*exp (-S n))
    (hmert : Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, a<log (f (k n) n:ℝ)/L n := by
  have hS := Param.phase_S_atTop (show Tendsto (fun n => S n/Param.L n) atTop atTop from hSL)
  have hlow := harmonic_lower_eventual S k hSL hcap hk htEq hmert
  have hlogSL := Real.tendsto_log_atTop.comp hSL
  let δ := (1/2-a)/2
  have hδ:0<δ := by dsimp [δ]; linarith
  have hpow := (tendsto_rpow_atTop hδ).comp X_tendsto
  filter_upwards [hlow,hcap,hγ,hS.eventually_gt_atTop 0,
    X_tendsto.eventually_gt_atTop 1,L_tendsto.eventually_ge_atTop (max 1 (1/gam)),
    hlogSL.eventually_ge_atTop 1,hpow.eventually_ge_atTop (4/δ)] with n hf hcap hγ hs hx hl hlogSL hp
  have hx0:0<X n := by linarith
  have hl0:0<L n := by linarith [le_max_left (1:ℝ) (1/gam)]
  have hl1 : 1≤L n := (le_max_left _ _).trans hl
  have hγL : 1≤gam*L n := by
    have H := (div_le_iff₀ hgam).mp ((le_max_right _ _).trans hl)
    linarith
  have hSsqrt : (X n)^(1/2:ℝ)≤S n := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hs.le,by nlinarith only [mul_le_mul_of_nonneg_right hγL hx0.le,hγ]⟩
  have hlogS : log (S n)≤L n := by
    have H := Real.log_le_log hs hcap
    rw [Real.log_rpow hx0] at H
    change log (S n)≤L n
    change log (S n)≤(3/5:ℝ)*L n at H
    linarith
  have hlog : log (S n/L n)≤L n := by
    rw [Real.log_div hs.ne' hl0.ne']
    linarith [Real.log_nonneg hl1]
  change 1≤log (S n/L n) at hlogSL
  have hLbound := Real.log_le_rpow_div hx0.le hδ
  change L n≤(X n)^δ/δ at hLbound
  change 4/δ≤(X n)^δ at hp
  have H := (div_le_iff₀ hδ).mp hp
  have hLsmall : 4*L n≤(X n)^(1/2-a) := by
    have J := mul_le_mul_of_nonneg_right H (show 0≤(X n)^δ by positivity)
    have J' : 4*(X n)^δ≤δ*((X n)^δ*(X n)^δ) := by nlinarith only [J]
    rw [← Real.rpow_add hx0] at J'
    have hδeq : δ+δ=1/2-a := by dsimp [δ]; ring
    rw [hδeq] at J'
    have K := (le_div_iff₀ hδ).mp hLbound
    apply le_of_mul_le_mul_right _ hδ
    nlinarith only [J',K]
  have H1 : (X n)^a*L n < (1/2:ℝ)*(X n)^(1/2:ℝ) := by
    have J := mul_le_mul_of_nonneg_left hLsmall (show 0≤(X n)^a by positivity)
    have hpoweq : (X n)^a*(X n)^(1/2-a) = (X n)^(1/2:ℝ) := by rw [← Real.rpow_add hx0]; congr 1; ring
    rw [hpoweq] at J
    nlinarith only [J,Real.rpow_pos_of_pos hx0 (1/2:ℝ)]
  have H2 : (X n)^a < (1/2:ℝ)*(S n/log (S n/L n)) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (by linarith : 0<log (S n/L n))).mpr
    have J := mul_le_mul_of_nonneg_left hlog (show 0≤(X n)^a by positivity)
    linarith only [J,H1,hSsqrt]
  have H3 := H2.trans hf
  have hlogF := Real.log_lt_log (Real.rpow_pos_of_pos hx0 a) H3
  rw [Real.log_rpow hx0] at hlogF
  exact (lt_div_iff₀ hl0).mpr hlogF

#print axioms critical_S_cap
#print axioms critical_harmonic_log_lower
end Erdos983Intermediate.Growth
