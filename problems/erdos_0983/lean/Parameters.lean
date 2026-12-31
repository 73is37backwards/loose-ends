module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic

@[expose] public section

open Filter Real
open scoped Topology
namespace Erdos983Intermediate.Param

/-- An exponential dominates an arbitrary quadratic plus linear term. -/
theorem exp_sub_quadratic_linear (a b c : ℝ) (ha : 0 < a) :
    Tendsto (fun L : ℝ => exp (a*L) - b*L^2 - c*L) atTop atTop := by
  let K := |b| + |c| + 1
  have H := tendsto_exp_mul_div_rpow_atTop 2 a ha
  have H' : ∀ᶠ L : ℝ in atTop, K ≤ exp (a*L) / L^2 := by
    simpa only [Real.rpow_ofNat] using H.eventually_ge_atTop K
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id (α := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),H'] with L hL hd
  have hlpos : 0 < L^2 := by positivity
  have hmul := (le_div_iff₀ hlpos).mp hd
  have hLsq : L ≤ L^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg L)
  have hc := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith : 0 ≤ L)
  have hc' := mul_le_mul_of_nonneg_left hLsq (abs_nonneg c)
  dsimp [K] at hmul
  dsimp
  nlinarith

theorem exp_neg_linear (a : ℝ) (ha : 0 < a) :
    Tendsto (fun L : ℝ => exp (-a*L)) atTop (𝓝 0) := by
  exact tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ha) tendsto_id)

theorem exp_ratio (a b : ℝ) (hab : a < b) :
    Tendsto (fun L : ℝ => exp (a*L)/exp (b*L)) atTop (𝓝 0) := by
  convert exp_neg_linear (b-a) (sub_pos.mpr hab) using 1
  funext L
  rw [← Real.exp_sub]
  congr 1
  ring

/-- For 0<η<1/2, B^d exp(C L)/n tends to zero (B=exp(exp(2ηL)), n=exp(exp L)). -/
theorem double_exp_ratio (η d C : ℝ) (_hη : 0 < η) (hη' : 2*η < 1) :
    Tendsto (fun L : ℝ => exp (d*exp (2*η*L)+ C*L-exp L)) atTop (𝓝 0) := by
  have h₁ := (exp_ratio (2*η) 1 hη')
  have h₂ : Tendsto (fun L : ℝ => L / exp L) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_rpow_exp_atTop (1:ℝ)).tendsto_div_nhds_zero
  have h₃ : Tendsto (fun L : ℝ => d*(exp (2*η*L)/exp L)+C*(L/exp L)) atTop (𝓝 0) := by
    simpa [one_mul] using (h₁.const_mul d).add (h₂.const_mul C)
  have hsmall : ∀ᶠ L : ℝ in atTop, d*(exp (2*η*L)/exp L)+C*(L/exp L) < 1/2 :=
    h₃.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hbig : Tendsto (fun L : ℝ => exp L - d*exp (2*η*L)-C*L) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop.const_mul_atTop (by norm_num : 0<(1:ℝ)/2))
    filter_upwards [hsmall] with L hs
    have Hpos := exp_pos L
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ Hpos] at hs
    linarith
  convert tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hbig) using 1
  funext L
  simp only [Function.comp_apply]
  congr 1
  ring
end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param


theorem rankin_local {p y : ℕ} (hp : p.Prime) (hpy : p ≤ y)
    (hv : (1:ℝ) / log y ≤ 1/2) :
    0 ≤ (1-(p:ℝ)^((1:ℝ)/log y-1))⁻¹ ∧
    (1-(p:ℝ)^((1:ℝ)/log y-1))⁻¹ ≤ exp (4*exp 1/(p:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hy : (p:ℝ) ≤ y := by exact_mod_cast hpy
  have hylog : 0 < log y := log_pos (by linarith)
  let v : ℝ := 1 / log y
  let s : ℝ := (p:ℝ)^(v-1)
  have hv0 : 0 ≤ v := by positivity
  have hs0 : 0 ≤ s := Real.rpow_nonneg hp0.le _
  have hs2 : s*s ≤ 1/2 := by
    calc
      s*s = (p:ℝ)^((v-1)+(v-1)) := (Real.rpow_add hp0 _ _).symm
      _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hv])
      _ = (p:ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1/2 := by rw [inv_eq_one_div, div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have hs75 : s ≤ 3/4 := by nlinarith
  have hslt : s<1:=by linarith
  have hsp : s ≤ exp 1/(p:ℝ) := by
    have H : log (p:ℝ) * v ≤ 1 := by
      have hh := log_le_log hp0 hy
      dsimp [v]
      rw [mul_one_div, div_le_iff₀ hylog]
      simpa using hh
    calc
      s = exp (log (p:ℝ) * (v-1)) := Real.rpow_def_of_pos hp0 _
      _ = exp (log (p:ℝ) * v - log (p:ℝ)) := by congr 1; ring
      _ = exp (log (p:ℝ) * v) / exp (log (p:ℝ)) := Real.exp_sub _ _
      _ = exp (log (p:ℝ) * v)/(p:ℝ) := by rw [Real.exp_log hp0]
      _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr H) hp0.le
  change 0 ≤ (1-s)⁻¹ ∧ (1-s)⁻¹ ≤ _
  constructor
  · positivity
  calc
    (1-s)⁻¹ ≤ 4*s+1 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0<1-s)]
      nlinarith [mul_nonneg hs0 (show 0 ≤ 3/4-s by linarith)]
    _ ≤ exp (4*s) := Real.add_one_le_exp _
    _ ≤ exp (4*exp 1/(p:ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc]
      gcongr

theorem rankin_prod {y : ℕ} (hv : (1:ℝ)/log y ≤ 1/2) :
    ∏ p ∈ y.primesLE, (1-(p:ℝ)^((1:ℝ)/log y-1))⁻¹ ≤
      exp (4*exp 1 * ∑ p ∈ y.primesLE, (1:ℝ)/(p:ℝ)) := by
  calc
    _ ≤ ∏ p ∈ y.primesLE, exp (4*exp 1/(p:ℝ)) :=
      Finset.prod_le_prod₀ (fun p hp => (rankin_local (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 hv).1)
        (fun p hp => (rankin_local (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 hv).2)
    _ = _ := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring

theorem omega_local {p : ℕ} (hp : p.Prime) {z : ℝ} (hz : 0≤z) :
    1+z/((p:ℝ)-1) ≤ exp (2*z/(p:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0<(p:ℝ) := by linarith
  have hp1 : 0<(p:ℝ)-1 := by linarith
  have H : z/((p:ℝ)-1) ≤ 2*z/(p:ℝ) := by
    rw [div_le_div_iff₀ hp1 hp0]
    nlinarith [mul_nonneg hz (show 0≤(p:ℝ)-2 by linarith)]
  calc
    _ ≤ 2*z/(p:ℝ)+1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

theorem omega_prod {y : ℕ} {z : ℝ} (hz : 0≤z) :
    ∏ p ∈ y.primesLE, (1+z/((p:ℝ)-1)) ≤
      exp (2*z * ∑ p ∈ y.primesLE, (1:ℝ)/(p:ℝ)) := by
  calc
    _ ≤ ∏ p ∈ y.primesLE, exp (2*z/(p:ℝ)) :=
      Finset.prod_le_prod₀ (fun p hp => by
        have hpp : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have hh : 0 ≤ (p:ℝ)-1 := by linarith
        positivity)
        (fun p hp => omega_local (Nat.mem_primesLE.mp hp).2 hz)
    _ = _ := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring
end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param


noncomputable def L (n : ℕ) : ℝ := Real.log (Real.log n)
noncomputable def cut (a : ℝ) (n : ℕ) : ℕ := ⌊Real.exp (Real.exp (a*L n))⌋₊

theorem L_tendsto : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem cutReal_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => exp (exp (a*L n))) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (L_tendsto.const_mul_atTop ha))

theorem cut_le (a : ℝ) (n : ℕ) : (cut a n : ℝ) ≤ exp (exp (a*L n)) :=
  Nat.floor_le (by positivity)

theorem cut_large (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (cut a n : ℝ)) atTop atTop := by
  have hh : Tendsto (fun n => (1:ℝ)/2 * exp (exp (a*L n))) atTop atTop :=
    (cutReal_tendsto a ha).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [(cutReal_tendsto a ha).eventually_ge_atTop 2] with n hn
  have H := Nat.lt_floor_add_one (exp (exp (a*L n)))
  dsimp [cut]
  linarith

theorem cut_lower (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n in atTop, exp (exp (a*L n))/2 ≤ cut a n := by
  filter_upwards [(cutReal_tendsto a ha).eventually_ge_atTop 2] with n hn
  have H := Nat.lt_floor_add_one (exp (exp (a*L n)))
  dsimp [cut]
  linarith

theorem cut_log_upper (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n in atTop, log (cut a n) ≤ exp (a*L n) := by
  filter_upwards [(cut_large a ha).eventually_ge_atTop 1] with n hn
  have H := log_le_log (by linarith : 0<(cut a n:ℝ)) (cut_le a n)
  simpa only [Real.log_exp] using H

theorem cut_loglog_upper (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n in atTop, log (log (cut a n)) ≤ a*L n := by
  filter_upwards [(cut_large a ha).eventually_ge_atTop 2,cut_log_upper a ha] with n hn hh
  have H := log_le_log (log_pos (by linarith : 1<(cut a n:ℝ))) hh
  simpa only [Real.log_exp] using H

theorem cut_log_lower (a : ℝ) (ha : 0<a) :
    ∀ᶠ n in atTop, exp (a*L n)/2 ≤ log (cut a n) := by
  have h := tendsto_exp_atTop.comp (L_tendsto.const_mul_atTop ha)
  filter_upwards [cut_lower a ha,h.eventually_ge_atTop (2*log 2)] with n hlow hex
  have H := log_le_log (by positivity : 0<exp (exp (a*L n))/2) hlow
  have hxne : exp (exp (a*L n)) ≠ 0 := (exp_pos _).ne'
  rw [Real.log_div hxne (by norm_num),Real.log_exp] at H
  simp only [Function.comp_apply] at hex
  linarith

theorem cut_invlog_small (a : ℝ) (ha : 0<a) :
    ∀ᶠ n in atTop, (1:ℝ)/log (cut a n) ≤ 1/2 := by
  filter_upwards [(tendsto_log_atTop.comp (cut_large a ha)).eventually_ge_atTop 2] with n hn
  exact one_div_le_one_div_of_le (by norm_num) hn

theorem cut_ratio (a : ℝ) (ha : 0<a) :
    ∀ᶠ n in atTop, exp (a*L n)/2 ≤ log (cut (2*a) n) / log (cut a n) := by
  filter_upwards [cut_log_lower (2*a) (by positivity : 0<2*a),
    cut_log_upper a ha, (cut_large a ha).eventually_ge_atTop 2] with n hlo hhi hn
  have hlog : 0<log (cut a n) := log_pos (by linarith)
  rw [le_div_iff₀ hlog]
  calc
    _ ≤ exp (a*L n)/2 * exp (a*L n) := by gcongr
    _ = exp ((2*a)*L n)/2 := by rw [show (2*a)*L n = a*L n+a*L n by ring,Real.exp_add]; ring
    _ ≤ _ := hlo

end Erdos983Intermediate.Param

open Filter Real Finset
open scoped Topology BigOperators
namespace Erdos983Intermediate.Param

/-- Mertens (1874), p. 52, (13): the reciprocal-prime sum is loglog Y plus
a bounded term. Only the eventual upper estimate is used. -/
def PublishedMertens : Prop :=
  ∃ D : ℝ, ∀ᶠ Y : ℕ in atTop,
    ∑ p ∈ Y.primesLE, (1:ℝ)/(p:ℝ) ≤ log (log Y) + D

theorem mertens_cut (a : ℝ) (ha : 0<a) (published : PublishedMertens) :
    ∃ D : ℝ, ∀ᶠ n in atTop,
      ∑ p ∈ (cut a n).primesLE, (1:ℝ)/(p:ℝ) ≤ a*L n + D := by
  obtain ⟨D,hD⟩ := published
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hD
  refine ⟨D,?_⟩
  filter_upwards [(cut_large a ha).eventually_ge_atTop (Y:ℝ),cut_loglog_upper a ha] with n hn hlog
  have hn' : Y ≤ cut a n := by exact_mod_cast hn
  linarith [hY _ hn']

theorem exp_neg_scaled_exp (a d c : ℝ) (ha : 0<a) (hd : 0<d) :
    Tendsto (fun x : ℝ => exp (c*x-d*exp (a*x))) atTop (𝓝 0) := by
  have H := (exp_sub_quadratic_linear a 0 (c/d) ha).const_mul_atTop hd
  convert tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H) using 1
  funext x
  simp only [Function.comp_apply]
  congr 1
  field_simp
  ring

theorem rankin_normalized (a C : ℝ) (ha : 0<a) (published : PublishedMertens) :
    Tendsto (fun n =>
      exp (C*L n) * (cut (2*a) n : ℝ)^(-(1:ℝ)/log (cut a n)) *
      ∏ p ∈ (cut a n).primesLE, (1-(p:ℝ)^((1:ℝ)/log (cut a n)-1))⁻¹)
      atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := mertens_cut a ha published
  have H := (exp_neg_scaled_exp a (1/2) (C+4*exp 1*a) ha (by norm_num)).comp L_tendsto
  have H' := H.const_mul (exp (4*exp 1*D))
  simp only [mul_zero] at H'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H' ?_ ?_
  · filter_upwards [cut_invlog_small a ha] with n hn
    have Hpos : 0≤ ∏ p ∈ (cut a n).primesLE, (1-(p:ℝ)^((1:ℝ)/log (cut a n)-1))⁻¹ :=
      Finset.prod_nonneg (fun p hp => (rankin_local (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 hn).1)
    positivity
  · filter_upwards [cut_invlog_small a ha, cut_ratio a ha, hD,
      (cut_large (2*a) (by positivity : 0<2*a)).eventually_ge_atTop 1] with n hv hr hd hb
    have hB : 0 < (cut (2*a) n :ℝ) := by linarith
    have hpow : (cut (2*a) n : ℝ)^(-(1:ℝ)/log (cut a n)) ≤ exp (-(exp (a*L n)/2)) := by
      rw [Real.rpow_def_of_pos hB]
      apply Real.exp_le_exp.mpr
      rw [neg_div, mul_neg, neg_le_neg_iff]
      simpa [div_eq_mul_inv] using hr
    have hprod : ∏ p ∈ (cut a n).primesLE, (1-(p:ℝ)^((1:ℝ)/log (cut a n)-1))⁻¹ ≤
        exp (4*exp 1*(a*L n+D)) := by
      apply (rankin_prod hv).trans
      apply Real.exp_le_exp.mpr
      gcongr
    have hprod0 : 0≤ ∏ p ∈ (cut a n).primesLE, (1-(p:ℝ)^((1:ℝ)/log (cut a n)-1))⁻¹ :=
      Finset.prod_nonneg (fun p hp => (rankin_local (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 hv).1)
    calc
      _ ≤ exp (C*L n)*exp (-(exp (a*L n)/2))*exp (4*exp 1*(a*L n+D)) := by gcongr
      _ = _ := by
        simp only [Function.comp_apply]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

theorem omega_normalized (a C gamma z : ℝ) (ha : 0<a) (hz : 0≤z)
    (hchoice : C+2*z*a < gamma*log z) (published : PublishedMertens) :
    Tendsto (fun n =>
      exp (C*L n-gamma*L n*log z) *
      ∏ p ∈ (cut a n).primesLE, (1+z/((p:ℝ)-1))) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := mertens_cut a ha published
  have H := (exp_neg_linear (gamma*log z-C-2*z*a) (by linarith)).comp L_tendsto
  have H' := H.const_mul (exp (2*z*D))
  simp only [mul_zero] at H'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H' ?_ ?_
  · filter_upwards with n
    have hp : 0≤ ∏ p ∈ (cut a n).primesLE, (1+z/((p:ℝ)-1)) :=
      Finset.prod_nonneg (fun p hp => by
        have hpp : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have hh : 0 ≤ (p:ℝ)-1 := by linarith
        positivity)
    positivity
  · filter_upwards [hD] with n hd
    have hprod := (omega_prod (y := cut a n) hz).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*z)))
    calc
      _ ≤ exp (C*L n-gamma*L n*log z)*exp (2*z*(a*L n+D)) := by gcongr
      _ = _ := by
        simp only [Function.comp_apply]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end Erdos983Intermediate.Param

open Filter Real Finset
open scoped Topology BigOperators
namespace Erdos983Intermediate.Param

theorem exp_exp_L {n : ℕ} (hn : 1<n) : exp (exp (L n)) = n := by
  have hnR : (1:ℝ)<n := by exact_mod_cast hn
  unfold L
  rw [Real.exp_log (Real.log_pos hnR),Real.exp_log (by linarith : 0<(n:ℝ))]

theorem cut_pow_normalized (a C : ℝ) (ha : 0<a) (ha' : 2*a<1) (d : ℕ) :
    Tendsto (fun n => (cut (2*a) n : ℝ)^d * exp (C*L n)/(n:ℝ)) atTop (𝓝 0) := by
  have H := (double_exp_ratio a (d:ℝ) C ha ha').comp L_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have Hn := exp_exp_L hn
    simp only [Function.comp_apply]
    rw [Real.exp_sub,Real.exp_add,Hn,Real.exp_nat_mul]
    gcongr
    exact cut_le _ _

theorem inv_cut_normalized (a C : ℝ) (ha : 0<a) :
    Tendsto (fun n => exp (C*L n)/(cut a n:ℝ)) atTop (𝓝 0) := by
  have H := ((exp_neg_scaled_exp a 1 C ha (by norm_num)).comp L_tendsto).const_mul 2
  simp only [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [cut_lower a ha] with n hn
    simp only [Function.comp_apply,one_mul]
    rw [Real.exp_sub]
    calc
      _ ≤ exp (C*L n)/(exp (exp (a*L n))/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hn
      _ = _ := by ring

/-- Finite moment product used by small_prime_tail, bounded by the previous omega product. -/
theorem finite_moment_prod_le {y : ℕ} {z : ℝ} (hz : 1≤z) :
    (∏ p ∈ y.primesLE, (1+(z-1)/(p:ℝ))) ≤ (∏ p ∈ y.primesLE, (1+z/((p:ℝ)-1))) := by
  apply Finset.prod_le_prod₀
  · intro p hp
    have H : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have H' : 0 ≤ z-1 := by linarith
    positivity
  · intro p hp
    have H : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : 0<(p:ℝ) := by linarith
    have hp1 : 0<(p:ℝ)-1 := by linarith
    apply add_le_add_right
    rw [div_le_div_iff₀ hp0 hp1]
    nlinarith

theorem small_omega_floor_normalized (a C gamma z : ℝ) (ha : 0<a) (_hg : 0<gamma)
    (hz : 1≤z) (hchoice : C+2*z*a < gamma*log z) (published : PublishedMertens) :
    Tendsto (fun n =>
      exp (C*L n) * (∏ p ∈ (cut a n).primesLE, (1+(z-1)/(p:ℝ)))/
        z^(⌊gamma*L n⌋₊+1))
      atTop (𝓝 0) := by
  have H := omega_normalized a C gamma z ha (by linarith) hchoice published
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards with n
    have hprod : 0 ≤ ∏ p ∈ (cut a n).primesLE, (1+(z-1)/(p:ℝ)) :=
      Finset.prod_nonneg (fun p hp => by
        have hpp : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have hz' : 0≤z-1 := by linarith
        positivity)
    positivity
  · filter_upwards [L_tendsto.eventually_ge_atTop 0] with n hn
    have hz0 : 0<z := by linarith
    have hs : exp (gamma*L n*log z) ≤ z^(⌊gamma*L n⌋₊+1) := by
      have hh := Nat.lt_floor_add_one (gamma*L n)
      rw [← Real.rpow_natCast z,Real.rpow_def_of_pos hz0]
      apply Real.exp_le_exp.mpr
      push_cast
      have hlog : 0≤log z := Real.log_nonneg hz
      nlinarith [mul_nonneg hlog (sub_nonneg.mpr hh.le)]
    rw [Real.exp_sub]
    have hprod : 0 ≤ ∏ p ∈ (cut a n).primesLE, (1+(z-1)/(p:ℝ)) :=
      Finset.prod_nonneg (fun p hp => by
        have hpp : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        have hz' : 0≤z-1 := by linarith
        positivity)
    calc
      _ ≤ exp (C*L n)*(∏ p ∈ (cut a n).primesLE, (1+(z-1)/(p:ℝ)))/exp (gamma*L n*log z) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hs
      _ = (exp (C*L n)/exp (gamma*L n*log z)) * (∏ p ∈ (cut a n).primesLE, (1+(z-1)/(p:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_moment_prod_le hz) (by positivity)

end Erdos983Intermediate.Param

open Filter Real Finset
open scoped Topology BigOperators
namespace Erdos983Intermediate.Param

noncomputable def den (C : ℝ) (n : ℕ) : ℕ := ⌈exp ((C+4)*L n)⌉₊
noncomputable def lb (a : ℝ) (n : ℕ) : ℕ := ⌊exp (exp (a*L n)/4)⌋₊

theorem den_pos (C : ℝ) (n : ℕ) : 0<den C n := by
  have H := Nat.le_ceil (exp ((C+4)*L n))
  have HH := exp_pos ((C+4)*L n)
  by_contra! h
  have hz : den C n=0 := by omega
  rw [← show den C n = ⌈exp ((C+4)*L n)⌉₊ from rfl,hz,Nat.cast_zero] at H
  linarith

theorem den_upper (C : ℝ) (hC : 0<C) :
    ∀ᶠ n in atTop, (8*(den C n :ℝ)) ≤ exp ((C+6)*L n) := by
  filter_upwards [L_tendsto.eventually_ge_atTop 8] with n hn
  have hpos : 0≤(C+4)*L n := by positivity
  have hE : 1≤exp ((C+4)*L n) := Real.one_le_exp hpos
  have hd := Nat.ceil_lt_add_one (exp_pos ((C+4)*L n)).le
  change (den C n:ℝ) < exp ((C+4)*L n)+1 at hd
  have hL : 8≤exp (L n) := by linarith [Real.add_one_le_exp (L n)]
  have hL2 : 2≤exp (L n) := by linarith
  calc
    _ ≤ 8*(2*exp ((C+4)*L n)) := by linarith
    _ ≤ exp (L n)*(exp (L n)*exp ((C+4)*L n)) := by gcongr
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring

theorem lb_lower (a : ℝ) (ha : 0<a) :
    ∀ᶠ n in atTop, exp (exp (a*L n)/4)/2 ≤ (lb a n:ℝ) := by
  have h := tendsto_exp_atTop.comp
    ((tendsto_exp_atTop.comp (L_tendsto.const_mul_atTop ha)).atTop_div_const (by norm_num : 0<(4:ℝ)))
  filter_upwards [h.eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply] at hn
  have H := Nat.lt_floor_add_one (exp (exp (a*L n)/4))
  dsimp [lb]
  linarith

/-ed lower size of each prime band dominates every
exp(O(L²)) quantity, with natural flooring accounted for. -/
theorem lb_dominates (a b c : ℝ) (ha : 0<a) :
    ∀ᶠ n in atTop, exp (b*(L n)^2+c*L n) ≤ (lb a n:ℝ) := by
  have H := ((exp_sub_quadratic_linear a (4*b) (4*c) ha).atTop_div_const (by norm_num : 0<(4:ℝ))).comp L_tendsto
  filter_upwards [H.eventually_ge_atTop (log 2),lb_lower a ha] with n hn hlb
  simp only [Function.comp_apply] at hn
  have h : b*(L n)^2+c*L n+ log 2 ≤ exp (a*L n)/4 := by linarith
  apply le_trans _ hlb
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  linarith

theorem density_size_gate (C Q a : ℝ) (hC : 0<C) (hQ : 0<Q) (ha : 0<a)
    (h : ℕ→ℕ) (hh : ∀ᶠ n in atTop, 0<h n ∧ (h n:ℝ) ≤ Q*L n) :
    ∀ᶠ n in atTop, 0<den C n ∧ 8*den C n*h n≤lb a n ∧
      4*den C n*((h n-1)*(8*den C n)^h n+1)≤lb a n := by
  let K := C+6
  have hK : 0<K := by dsimp [K]; linarith
  have hE := (exp_sub_quadratic_linear 1 0 Q (by norm_num)).comp L_tendsto
  filter_upwards [hh,den_upper C hC,L_tendsto.eventually_ge_atTop 2,
    hE.eventually_ge_atTop 0, lb_dominates a 0 (K+1) ha,
    lb_dominates a (Q*K) (K+2) ha] with n hn hd hL hExp hLB hLB2
  have hExp' : Q*L n ≤ exp (L n) := by
    simpa [Function.comp_apply,one_mul] using hExp
  have hhexp : (h n:ℝ) ≤ exp (L n) := hn.2.trans hExp'
  have hexp2 : 2≤exp (L n) := by linarith [Real.add_one_le_exp (L n)]
  have hD : 0<den C n:=den_pos C n
  have hD' : (8*(den C n:ℝ))≤exp (K*L n) := hd
  have hp : (8*(den C n:ℝ))^(h n) ≤ exp (Q*K*(L n)^2) := by
    calc
      _ ≤ (exp (K*L n))^(h n) := by gcongr
      _ = exp ((h n:ℝ)*(K*L n)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have J := mul_le_mul_of_nonneg_right hn.2 (by positivity : 0≤K*L n)
        nlinarith
  refine ⟨hD,?_,?_⟩
  · have H : 8*(den C n:ℝ)*(h n:ℝ) ≤ (lb a n:ℝ) := by
      calc
        _ ≤ exp (K*L n)*exp (L n) := by gcongr
        _ = exp ((K+1)*L n) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by simpa using hLB
    exact_mod_cast H
  · have Hsub : ((h n-1:ℕ):ℝ) ≤ exp (L n) :=
      (by exact_mod_cast Nat.sub_le (h n) 1 : ((h n-1:ℕ):ℝ)≤h n).trans hhexp
    have H4 : 4*(den C n:ℝ)≤exp (K*L n) := by linarith
    have Hpow1 : 1≤exp (L n+Q*K*(L n)^2) := by apply Real.one_le_exp; positivity
    have H : 4*(den C n:ℝ)*(((h n-1:ℕ):ℝ)*(8*(den C n:ℝ))^(h n)+1) ≤ lb a n := by
      calc
        _ ≤ exp (K*L n)*(exp (L n)*exp (Q*K*(L n)^2)+1) := by gcongr
        _ = exp (K*L n)*(exp (L n+Q*K*(L n)^2)+1) := by rw [Real.exp_add]
        _ ≤ exp (K*L n)*(2*exp (L n+Q*K*(L n)^2)) := by gcongr; linarith
        _ ≤ exp (K*L n)*(exp (L n)*exp (L n+Q*K*(L n)^2)) := by gcongr
        _ = exp (Q*K*(L n)^2+(K+2)*L n) := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := hLB2
    exact_mod_cast H

end Erdos983Intermediate.Param

open Filter Real Finset
open scoped Topology BigOperators
namespace Erdos983Intermediate.Param

theorem excess_div_lower (t : ℕ) (ht : 8≤t) : (t:ℝ)/8 ≤ (t/4:ℕ) := by
  have H := Nat.mod_add_div t 4
  have H' := Nat.mod_lt t (by norm_num : 0<4)
  have hc : ((t%4:ℕ):ℝ)+4*((t/4:ℕ):ℝ) = t := by exact_mod_cast H
  have hm : ((t%4:ℕ):ℝ) < 4 := by exact_mod_cast H'
  have htR : (8:ℝ)≤t := by exact_mod_cast ht
  linarith

theorem excess_tendsto (C:ℝ) (t:ℕ→ℕ)
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-C*L n) ≤ t n) :
    Tendsto (fun n => (t n:ℝ)) atTop atTop := by
  have H := tendsto_exp_atTop.comp ((exp_sub_quadratic_linear 1 0 C (by norm_num)).comp L_tendsto)
  refine tendsto_atTop_mono' atTop ?_ H
  filter_upwards [ht,eventually_gt_atTop (1:ℕ)] with n hn hn'
  simp only [Function.comp_apply,one_mul,zero_mul,sub_zero]
  rwa [Real.exp_sub,exp_exp_L hn',div_eq_mul_inv,← Real.exp_neg,← neg_mul]

theorem log2_bound (n : ℕ) (hn : 4≤n) :
    (Nat.log 2 (4*n):ℝ) ≤ (2/log 2)*exp (L n) := by
  have hnR : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hn1 : 1<(n:ℝ) := by linarith
  have H := Nat.pow_log_le_self 2 (by omega : 4*n≠0)
  have hR : (2:ℝ)^(Nat.log 2 (4*n)) ≤ 4*(n:ℝ) := by exact_mod_cast H
  have Hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow,Real.log_mul (by norm_num) hn0.ne'] at Hl
  have H4 := Real.log_le_log (by norm_num : 0<(4:ℝ)) hnR
  unfold L
  rw [Real.exp_log (Real.log_pos hn1)]
  have hlog2 : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div,le_div_iff₀ hlog2]
  linarith

theorem density_total_gate (C : ℝ) (_hC:0<C) (t:ℕ→ℕ)
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-C*L n) ≤ t n) :
    ∀ᶠ n in atTop, 0<t n/4 ∧ 4*n*(Nat.log 2 (4*n))^2 ≤ (t n/4)*den C n := by
  let K := 2/log (2:ℝ)
  have hK : 0<K := by dsimp [K]; positivity
  have H := tendsto_exp_atTop.comp (L_tendsto.const_mul_atTop (by norm_num : 0<(2:ℝ)))
  filter_upwards [ht,(excess_tendsto C t ht).eventually_ge_atTop 8,
    eventually_ge_atTop (4:ℕ),H.eventually_ge_atTop (32*K^2)] with n htn ht8 hn hE
  have ht8' : 8≤t n := by exact_mod_cast ht8
  have hmod := excess_div_lower (t n) ht8'
  have hD : exp ((C+4)*L n)≤(den C n:ℝ) := Nat.le_ceil _
  have hLog := log2_bound n hn
  have hLog' : (Nat.log 2 (4*n):ℝ)^2 ≤ (K*exp (L n))^2 := by gcongr
  have hleft : 4*(n:ℝ)*(Nat.log 2 (4*n):ℝ)^2 ≤ (n:ℝ)*exp (4*L n)/8 := by
    calc
      _ ≤ 4*(n:ℝ)*(K*exp (L n))^2 := by gcongr
      _ = 4*(n:ℝ)*K^2*exp (2*L n) := by
        rw [show (2:ℝ)*L n = ((2:ℕ):ℝ)*L n by norm_num,Real.exp_nat_mul]
        ring
      _ ≤ 4*(n:ℝ)*(exp (2*L n)/32)*exp (2*L n) := by
        gcongr
        simp only [Function.comp_apply] at hE
        linarith
      _ = (n:ℝ)*exp (4*L n)/8 := by
        rw [show (4:ℝ)*L n = 2*L n+2*L n by ring,Real.exp_add]
        ring
  have hright : (n:ℝ)*exp (4*L n)/8 ≤ ((t n/4:ℕ):ℝ)*(den C n:ℝ) := by
    calc
      _ = (n:ℝ)*exp (-C*L n)/8*exp ((C+4)*L n) := by
        rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
        congr 3
        ring
      _ ≤ (t n:ℝ)/8 * exp ((C+4)*L n) := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨by omega,?_⟩
  exact_mod_cast hleft.trans hright

end Erdos983Intermediate.Param

open Filter Real Finset
open scoped Topology BigOperators
namespace Erdos983Intermediate.Param

theorem one_large_size_gate (C Q a : ℝ) (_hQ : 0<Q) (ha : 0<a) (ha' : 2*a<1)
    (t j : ℕ→ℕ) (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-C*L n) ≤ t n)
    (hj : ∀ᶠ n in atTop, (j n:ℝ)≤Q*L n) :
    ∀ᶠ n in atTop, j n*(cut (2*a) n)^3 ≤ t n/4 := by
  have H := cut_pow_normalized a (C+1) ha ha' 3
  have H' := (exp_sub_quadratic_linear 1 0 Q (by norm_num)).comp L_tendsto
  filter_upwards [ht,hj,H.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    H'.eventually_ge_atTop 0,(excess_tendsto C t ht).eventually_ge_atTop 8,
    eventually_gt_atTop (1:ℕ)] with n htn hjn hsmall hexp ht8 hn
  have hJ : (j n:ℝ) ≤ exp (L n) := hjn.trans (by simpa [Function.comp_apply,one_mul] using hexp)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs := (div_lt_iff₀ hn0).mp hsmall
  have hmul : (j n:ℝ)*(cut (2*a) n:ℝ)^3 * exp (C*L n) ≤ (n:ℝ)/8 := by
    calc
      _ ≤ exp (L n)*(cut (2*a) n:ℝ)^3*exp (C*L n) := by gcongr
      _ = (cut (2*a) n:ℝ)^3 * exp ((C+1)*L n) := by
        rw [show (C+1)*L n = L n+C*L n by ring,Real.exp_add]
        ring
      _ ≤ _ := by linarith
  have h1 := (le_div_iff₀ (exp_pos (C*L n))).mpr hmul
  have h2 : (n:ℝ)/8 / exp (C*L n) ≤ t n/8 := by
    calc
      _ = (n:ℝ)*exp (-C*L n)/8 := by
        rw [neg_mul,Real.exp_neg]
        ring
      _ ≤ _ := by linarith
  have h3 := excess_div_lower (t n) (by exact_mod_cast ht8)
  exact_mod_cast (h1.trans (h2.trans h3))

/-- An intermediate consequence of the prime number theorem, proved in
PrimeBand.lean and supplied by prime_band_from_PNT in the final proof. -/
def PublishedPrimeBand : Prop := ∃ c : ℝ, 0<c ∧ ∀ᶠ P:ℕ in atTop,
    c*Real.sqrt (P:ℝ) ≤ ((Nat.primeCounting' (2*P)-Nat.primeCounting' P:ℕ):ℝ)

theorem lb_primeband (a : ℝ) (ha : 0<a) (bands : PublishedPrimeBand) :
    ∀ᶠ n in atTop, ∀ P : ℕ, cut a n ≤ P →
      lb a n ≤ Nat.primeCounting' (2*P)-Nat.primeCounting' P := by
  obtain ⟨c,hc,hbands⟩ := bands
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hbands
  have H := (tendsto_exp_atTop.comp (L_tendsto.const_mul_atTop ha)).const_mul_atTop (by norm_num : 0<(1:ℝ)/2)
  have H' := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)
  filter_upwards [H'.eventually (gt_mem_nhds (by positivity : 0<c^2/2)),
    (cut_large a ha).eventually_ge_atTop (Y:ℝ),cut_lower a ha] with n hsmall hcut hcutlow
  intro P hP
  have hsmall' : exp (-(exp (a*L n)/2)) ≤ c^2/2 := by
    simp only [Function.comp_apply] at hsmall
    convert hsmall.le using 1
    congr 1
    ring
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)] at hsmall'
  have hpow : (exp (exp (a*L n)/4))^2 ≤ c^2*(cut a n:ℝ) := by
    calc
      _ = exp (exp (a*L n)/2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
        ring
      _ ≤ (c^2/2*exp (exp (a*L n)/2))*exp (exp (a*L n)/2) := by
        have h := mul_le_mul_of_nonneg_right hsmall' (exp_pos (exp (a*L n)/2)).le
        simpa using h
      _ = c^2*(exp (exp (a*L n))/2) := by
        rw [show c^2 / 2 * exp (exp (a*L n)/2) * exp (exp (a*L n)/2) = c^2/2*(exp (exp (a*L n)/2)*exp (exp (a*L n)/2)) by ring,
          ← Real.exp_add,show exp (a*L n)/2 + exp (a*L n)/2 = exp (a*L n) by ring]
        ring
      _ ≤ _ := by gcongr
  have hP' : (cut a n:ℝ) ≤ P := by exact_mod_cast hP
  have hLB : (lb a n:ℝ) ≤ exp (exp (a*L n)/4) := Nat.floor_le (by positivity)
  have hsquare : (lb a n:ℝ)^2 ≤ (c*Real.sqrt (P:ℝ))^2 := by
    calc
      _ ≤ (exp (exp (a*L n)/4))^2 := by gcongr
      _ ≤ c^2*(cut a n:ℝ) := hpow
      _ ≤ c^2*(P:ℝ) := by gcongr
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hsqrt : (lb a n:ℝ) ≤ c*Real.sqrt (P:ℝ) := by
    nlinarith [Real.sqrt_nonneg (P:ℝ),mul_nonneg hc.le (Real.sqrt_nonneg (P:ℝ))]
  have hYP : Y ≤ P := (by exact_mod_cast hcut : Y≤cut a n).trans hP
  exact_mod_cast hsqrt.trans (hY P hYP)

end Erdos983Intermediate.Param

open Filter Real
open scoped Topology
namespace Erdos983Intermediate.Param

noncomputable def targetR (c e : ℝ) (n : ℕ) : ℕ := ⌊(c+e)*L n⌋₊
noncomputable def targetU (c e : ℝ) (n : ℕ) : ℕ := ⌊(c+e/2)*L n⌋₊
noncomputable def targetK (n : ℕ) : ℕ := ⌊(1:ℝ)/10*L n⌋₊
noncomputable def targetH (c e : ℝ) (n : ℕ) : ℕ := (targetR c e n).sqrt+1
noncomputable def targetJ (c e : ℝ) (n : ℕ) : ℕ := targetR c e n/2+1

theorem budgets (c e : ℝ) (hc : 1 ≤ c) (he : 0 < e) :
    ∀ᶠ n in atTop,
      0 < targetH c e n ∧ 0 < targetJ c e n ∧
      targetU c e n + targetH c e n + targetH c e n ≤ targetR c e n ∧
      targetR c e n < targetH c e n * targetH c e n ∧
      targetJ c e n + 2*targetK n ≤ targetR c e n ∧
      targetR c e n + 1 ≤ 2*targetJ c e n ∧
      (targetH c e n:ℝ) ≤ (c+e+1)*L n ∧
      (targetJ c e n:ℝ) ≤ (c+e+1)*L n ∧
      (targetR c e n:ℝ) ≤ (c+e)*L n := by
  filter_upwards [L_tendsto.eventually_ge_atTop (64*(c+e)/e^2),
    L_tendsto.eventually_ge_atTop (12/e), L_tendsto.eventually_ge_atTop 10] with n hlarge hlarge' hL
  let r := targetR c e n
  let u := targetU c e n
  let K := targetK n
  let h := targetH c e n
  let j := targetJ c e n
  have hrup : (r:ℝ) ≤ (c+e)*L n := Nat.floor_le (by positivity)
  have hrlo := Nat.lt_floor_add_one ((c+e)*L n)
  have hu : (u:ℝ) ≤ (c+e/2)*L n := Nat.floor_le (by positivity)
  have hk : (K:ℝ) ≤ (1:ℝ)/10*L n := Nat.floor_le (by positivity)
  have hL0 : 0 ≤ L n := by linarith
  have hq : 0 ≤ c+e := by linarith
  have he2 : 0 < e^2 := by positivity
  have hlargeR : 64*(c+e) ≤ L n*e^2 := (div_le_iff₀ he2).mp hlarge
  have hlargeR' : 12 ≤ L n*e := (div_le_iff₀ he).mp hlarge'
  have hsqNat := Nat.sqrt_le' r
  have hsq : (r.sqrt:ℝ)^2 ≤ (r:ℝ) := by exact_mod_cast hsqNat
  have hbound : (r.sqrt:ℝ) ≤ e*L n/8 := by
    have H := mul_le_mul_of_nonneg_right hlargeR hL0
    have H' : (r.sqrt:ℝ)^2 ≤ (e*L n/8)^2 := by nlinarith [hsq.trans hrup]
    have hn : 0 ≤ (r.sqrt:ℝ) := Nat.cast_nonneg _
    have hp : 0 ≤ e*L n/8 := by positivity
    nlinarith [sq_nonneg ((r.sqrt:ℝ)-e*L n/8)]
  have heqH : h = r.sqrt+1 := rfl
  have heqJ : j = r/2+1 := rfl
  have hHreal : (h:ℝ) = (r.sqrt:ℝ)+1 := by exact_mod_cast heqH
  have hJreal : (j:ℝ) ≤ (r:ℝ)/2+1 := by
    rw [heqJ,Nat.cast_add,Nat.cast_one]
    have H : ((r/2:ℕ):ℝ) ≤ (r:ℝ)/(2:ℕ) := Nat.cast_div_le
    norm_num at H ⊢
    linarith
  have hrlo' : (c+e)*L n < (r:ℝ)+1 := hrlo
  have hrL : L n-1 ≤ (r:ℝ) := by
    have H := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ c+e by linarith) hL0
    linarith
  have hhu : u+h+h ≤ r := by
    have H : (u:ℝ)+(h:ℝ)+(h:ℝ) ≤ (r:ℝ) := by
      rw [hHreal]
      nlinarith
    exact_mod_cast H
  have hjk : j+2*K ≤ r := by
    have H : (j:ℝ)+2*(K:ℝ) ≤ (r:ℝ) := by linarith
    exact_mod_cast H
  have hsq' : r < h*h := by rw [heqH]; exact Nat.lt_succ_sqrt _
  have hsen : r+1≤2*j := by rw [heqJ]; omega
  have hHpos : 0<h := by rw [heqH]; omega
  have hJpos : 0<j := by rw [heqJ]; omega
  have hHlin : (h:ℝ)≤(c+e+1)*L n := by
    have H : (r.sqrt:ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sqrt_le_self r
    rw [hHreal]
    nlinarith
  have hJlin : (j:ℝ)≤(c+e+1)*L n := by
    have H : 0≤(r:ℝ) := Nat.cast_nonneg _
    nlinarith
  exact ⟨hHpos,hJpos,hhu,hsq',hjk,hsen,hHlin,hJlin,hrup⟩

end Erdos983Intermediate.Param
