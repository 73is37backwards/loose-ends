module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic

@[expose] public section

open Filter Real Finset
open scoped Topology BigOperators
namespace Erdos983Intermediate.Phase

noncomputable def L (n : ℕ) : ℝ := Real.log (Real.log n)
noncomputable def R (S L : ℝ) : ℝ := S / log (S/L)
noncomputable def F (S L : ℝ) : ℝ := max (R S L) (4*S/log S)
noncomputable def y (M : ℝ) (S : ℕ → ℝ) (n : ℕ) : ℕ := ⌊exp (M*S n)⌋₊
noncomputable def D (S : ℕ → ℝ) (n : ℕ) : ℕ := ⌈exp (S n + 4*L n)⌉₊
noncomputable def lb (M : ℝ) (S : ℕ → ℝ) (n : ℕ) : ℕ := ⌊exp (M*S n/4)⌋₊

theorem L_tendsto : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem floor_exp_lower (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, exp (x n)/2 ≤ (⌊exp (x n)⌋₊ : ℝ) := by
  filter_upwards [(tendsto_exp_atTop.comp hx).eventually_ge_atTop 2] with n hn
  have H := Nat.lt_floor_add_one (exp (x n))
  simp only [Function.comp_apply] at hn
  linarith

theorem floor_exp_log_lower (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, x n - log 2 ≤ log (⌊exp (x n)⌋₊ : ℕ) := by
  filter_upwards [floor_exp_lower x hx] with n hn
  have H := log_le_log (by positivity : 0<exp (x n)/2) hn
  rw [Real.log_div (exp_pos _).ne' (by norm_num),Real.log_exp] at H
  exact H

theorem ceil_exp_upper (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, (⌈exp (x n)⌉₊ : ℝ) ≤ 2*exp (x n) := by
  filter_upwards [(tendsto_exp_atTop.comp hx).eventually_ge_atTop 1] with n hn
  have H := Nat.ceil_lt_add_one (exp_nonneg (x n))
  simp only [Function.comp_apply] at hn
  linarith

theorem y_tendsto (M : ℝ) (hM : 0<M) {S : ℕ→ℝ} (hS : Tendsto S atTop atTop) :
    Tendsto (fun n => (y M S n : ℝ)) atTop atTop := by
  have H := tendsto_exp_atTop.comp (hS.const_mul_atTop hM)
  refine tendsto_atTop_mono' atTop ?_ (H.const_mul_atTop (show 0<(1:ℝ)/2 by norm_num))
  filter_upwards [floor_exp_lower (fun n => M*S n) (hS.const_mul_atTop hM)] with n hn
  simpa [y,div_eq_mul_inv,mul_comm] using hn

theorem y_loglog_upper (M : ℝ) (hM : 0<M) {S : ℕ→ℝ} (hS : Tendsto S atTop atTop) :
    ∀ᶠ n in atTop, log (log (y M S n)) ≤ log (S n)+log M := by
  filter_upwards [(y_tendsto M hM hS).eventually_ge_atTop 2,hS.eventually_ge_atTop 1] with n hn hSn
  have H := Nat.floor_le (exp_nonneg (M*S n))
  change (y M S n:ℝ) ≤ exp (M*S n) at H
  have hlog := log_le_log (by linarith : 0<(y M S n:ℝ)) H
  rw [Real.log_exp] at hlog
  have := log_le_log (log_pos (by linarith : 1<(y M S n:ℝ))) hlog
  rw [Real.log_mul hM.ne' (by linarith : S n ≠ 0)] at this
  linarith

theorem normalized_square (M : ℝ) (hM : 1<M) {S : ℕ→ℝ} (hS : Tendsto S atTop atTop) :
    Tendsto (fun n => exp (S n)/(y M S n:ℝ)) atTop (𝓝 0) := by
  have H := (tendsto_exp_atBot.comp (hS.const_mul_atTop_of_neg (show 1-M<0 by linarith))).const_mul 2
  simp only [mul_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [floor_exp_lower (fun n => M*S n) (hS.const_mul_atTop (by linarith : 0<M))] with n hn
    calc
      _ ≤ exp (S n)/(exp (M*S n)/2) := div_le_div_of_nonneg_left (exp_nonneg _) (by positivity) hn
      _ = _ := by
        simp only [Function.comp_apply]
        rw [show (1-M)*S n = S n - M*S n by ring,Real.exp_sub]
        ring

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase
theorem density_size_gate (M : ℝ) (a : ℕ) (hM : 16*((a:ℝ)+2)<M)
    {S : ℕ→ℝ} {b : ℕ→ℕ} (hS : Tendsto S atTop atTop)
    (hSL : ∀ᶠ n in atTop, 4*L n ≤ S n)
    (hb : ∀ᶠ n in atTop, (b n:ℝ) ≤ S n) :
    ∀ᶠ n in atTop, 0<D S n ∧ 8*D S n*a ≤ lb M S n ∧
      4*D S n*((b n-1)*(8*D S n)^a+1) ≤ lb M S n := by
  have hM0 : 0<M := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hSLt : Tendsto (fun n => S n+4*L n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hS
    filter_upwards [L_tendsto.eventually_ge_atTop 0] with n hn
    linarith
  have hquarter : Tendsto (fun n => M*S n/4) atTop atTop := by
    convert hS.const_mul_atTop (show 0<M/4 by positivity) using 1
    funext n
    ring
  have hg : 0<M/4-(3*(a:ℝ)+5) := by linarith
  have hgap := tendsto_exp_atTop.comp (hS.const_mul_atTop hg)
  filter_upwards [ceil_exp_upper (fun n => S n+4*L n) hSLt,
    floor_exp_lower (fun n => M*S n/4) hquarter,
    hSL,hb,hS.eventually_ge_atTop (max 1 (a:ℝ)),
    (tendsto_exp_atTop.comp hS).eventually_ge_atTop 16,hgap.eventually_ge_atTop 2] with n hD hLB hL hbn hSn h16 h2
  simp only [Function.comp_apply] at h16 h2
  have hs : 1≤S n := le_trans (le_max_left _ _) hSn
  have haS : (a:ℝ)≤S n := le_trans (le_max_right _ _) hSn
  have h8 : 8*(D S n:ℝ) ≤ exp (3*S n) := by
    calc
      _ ≤ 16*exp (S n+4*L n) := by unfold D; linarith
      _ ≤ exp (S n)*exp (2*S n) := by
        gcongr
        linarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 : 4*(D S n:ℝ) ≤ exp (3*S n) := by linarith
  have hDpos : 0<D S n := by
    have H : exp (S n+4*L n)≤(D S n:ℝ) := Nat.le_ceil _
    have J : 0<(D S n:ℝ) := (exp_pos _).trans_le H
    exact_mod_cast J
  have hbig : exp ((3*(a:ℝ)+5)*S n) ≤ (lb M S n:ℝ) := by
    calc
      _ ≤ exp (M*S n/4)/2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
        have hh : exp ((M/4-(3*(a:ℝ)+5))*S n) ≥ 2 := h2
        calc
          _ ≤ exp ((3*(a:ℝ)+5)*S n)*exp ((M/4-(3*(a:ℝ)+5))*S n) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hLB
  have hpow : (8*(D S n:ℝ))^a ≤ exp ((3*(a:ℝ))*S n) := by
    calc
      _ ≤ (exp (3*S n))^a := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hSexp : S n ≤ exp (S n) := by linarith [Real.add_one_le_exp (S n)]
  have hba : ((b n-1:ℕ):ℝ) ≤ exp (S n) :=
    (by exact_mod_cast Nat.sub_le (b n) 1 : ((b n-1:ℕ):ℝ)≤b n).trans (hbn.trans hSexp)
  refine ⟨hDpos,?_,?_⟩
  · have H : 8*(D S n:ℝ)*(a:ℝ) ≤ (lb M S n:ℝ) := by
      calc
        _ ≤ exp (3*S n)*exp (S n) := by gcongr; exact haS.trans hSexp
        _ = exp (4*S n) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ exp ((3*(a:ℝ)+5)*S n) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (show 0≤S n by linarith)]
        _ ≤ _ := hbig
    exact_mod_cast H
  · have h1 : 1≤exp ((3*(a:ℝ)+1)*S n) := Real.one_le_exp (by positivity)
    have H : 4*(D S n:ℝ)*(((b n-1:ℕ):ℝ)*(8*(D S n:ℝ))^a+1) ≤ (lb M S n:ℝ) := by
      calc
        _ ≤ exp (3*S n)*(exp (S n)*exp ((3*(a:ℝ))*S n)+1) := by gcongr
        _ = exp (3*S n)*(exp ((3*(a:ℝ)+1)*S n)+1) := by rw [← Real.exp_add]; congr 2; ring_nf
        _ ≤ exp (3*S n)*(2*exp ((3*(a:ℝ)+1)*S n)) := by gcongr; linarith
        _ ≤ exp (3*S n)*(exp (S n)*exp ((3*(a:ℝ)+1)*S n)) := by gcongr; linarith
        _ = exp ((3*(a:ℝ)+5)*S n) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
        _ ≤ _ := hbig
    exact_mod_cast H

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase

noncomputable def T (M : ℝ) (S : ℕ→ℝ) (K : ℕ→ℕ) (n : ℕ) : ℕ :=
  (y M S n + 1)^(K n+1)

theorem excess_div_lower (t : ℕ) (ht : 8≤t) : (t:ℝ)/8 ≤ (t/4:ℕ) := by
  have H := Nat.mod_add_div t 4
  have H' := Nat.mod_lt t (by norm_num : 0<4)
  have hc : ((t%4:ℕ):ℝ)+4*((t/4:ℕ):ℝ) = t := by exact_mod_cast H
  have hm : ((t%4:ℕ):ℝ) < 4 := by exact_mod_cast H'
  have htR : (8:ℝ)≤t := by exact_mod_cast ht
  linarith

theorem excess_tendsto {S : ℕ→ℝ} {t : ℕ→ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-S n) ≤ t n)
    (hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0)) :
    Tendsto (fun n => (t n:ℝ)) atTop atTop := by
  have Hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have H := tendsto_exp_atTop.comp (Hlog.const_mul_atTop (by norm_num : 0<(1:ℝ)/2))
  refine tendsto_atTop_mono' atTop ?_ H
  filter_upwards [ht,hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop (1:ℕ)] with n hn hs hn'
  have hnR : (1:ℝ)<n := by exact_mod_cast hn'
  have hn0 : 0<(n:ℝ) := by linarith
  have h := (div_lt_iff₀ (log_pos hnR)).mp hs
  simp only [Function.comp_apply]
  calc
    _ ≤ exp (log n-S n) := by apply Real.exp_le_exp.mpr; linarith
    _ = (n:ℝ)*exp (-S n) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hn0]
    _ ≤ _ := hn

theorem support_size_gate (M : ℝ) (hM : 0<M) {S G : ℕ→ℝ} {t r j K : ℕ→ℕ}
    (hS : Tendsto S atTop atTop)
    (hG : ∀ᶠ n in atTop, 1≤G n)
    (hRG : ∀ᶠ n in atTop, (r n:ℝ)≤S n ∧ (j n:ℝ)≤S n ∧ (K n:ℝ)≤G n)
    (hsmall : Tendsto (fun n => S n*G n/log n) atTop (𝓝 0))
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-S n) ≤ t n) :
    ∀ᶠ n in atTop, r n*T M S K n ≤ t n/4 ∧
      j n*(r n*T M S K n)^3 ≤ t n/4 := by
  have Hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
    · filter_upwards [hS.eventually_ge_atTop 0,eventually_gt_atTop (1:ℕ)] with n hs hn
      have hnR : (1:ℝ)<n := by exact_mod_cast hn
      positivity
    · filter_upwards [hS.eventually_ge_atTop 0,hG,eventually_gt_atTop (1:ℕ)] with n hs hg hn
      have hnR : (1:ℝ)<n := by exact_mod_cast hn
      apply div_le_div_of_nonneg_right _ (log_pos hnR).le
      nlinarith
  let C := 6*M+11
  have hC : 0<C := by dsimp [C]; linarith
  have Hsmall' := hsmall.const_mul C
  simp only [mul_zero] at Hsmall'
  have Hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Hexp := tendsto_exp_atTop.comp (Hlog.const_mul_atTop (by norm_num : 0<(1:ℝ)/2))
  filter_upwards [hG,hRG,hS.eventually_ge_atTop 1,
    (tendsto_exp_atTop.comp hS).eventually_ge_atTop 2,
    Hsmall'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    Hexp.eventually_ge_atTop 8,(excess_tendsto ht Hsmall).eventually_ge_atTop 8,
    ht,eventually_gt_atTop (1:ℕ)] with n hg hr hs h2 hsm hE ht8 htn hn
  simp only [Function.comp_apply] at h2 hE
  have hnR : (1:ℝ)<n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hs0 : 0≤S n := by linarith
  have hSG : S n≤S n*G n := by nlinarith
  have h1 : (y M S n:ℝ)+1 ≤ exp ((M+1)*S n) := by
    have H : (y M S n:ℝ)≤exp (M*S n) := Nat.floor_le (by positivity)
    have H' : 1≤exp (M*S n) := Real.one_le_exp (by positivity)
    calc
      _ ≤ 2*exp (M*S n) := by linarith
      _ ≤ exp (S n)*exp (M*S n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hT : (T M S K n:ℝ) ≤ exp (2*(M+1)*S n*G n) := by
    calc
      _ = ((y M S n:ℝ)+1)^(K n+1) := by simp [T]
      _ ≤ exp ((M+1)*S n)^(K n+1) := by gcongr
      _ = exp (((K n+1:ℕ):ℝ) * ((M+1)*S n)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hK : (K n:ℝ)+1 ≤ 2*G n := by linarith [hr.2.2]
        nlinarith [mul_le_mul_of_nonneg_right hK (show 0≤(M+1)*S n by positivity)]
  have hrExp : (r n:ℝ) ≤ exp (S n) := hr.1.trans (by linarith [Real.add_one_le_exp (S n)])
  have hjExp : (j n:ℝ) ≤ exp (S n) := hr.2.1.trans (by linarith [Real.add_one_le_exp (S n)])
  have hRT : (r n:ℝ)*(T M S K n:ℝ) ≤ exp ((2*M+3)*S n*G n) := by
    calc
      _ ≤ exp (S n)*exp (2*(M+1)*S n*G n) := by gcongr
      _ = exp (S n+2*(M+1)*S n*G n) := by rw [Real.exp_add]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  have hJRT : (j n:ℝ)*((r n:ℝ)*(T M S K n:ℝ))^3 ≤ exp ((6*M+10)*S n*G n) := by
    calc
      _ ≤ exp (S n)*exp ((2*M+3)*S n*G n)^3 := by gcongr
      _ = exp (S n+3*((2*M+3)*S n*G n)) := by
        rw [← Real.exp_nat_mul,← Real.exp_add]
        norm_num
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  have hsm' : C*(S n*G n) ≤ log n/2 := by
    have hh := (div_lt_iff₀ (log_pos hnR)).mp (show C*(S n*G n)/log n < 1/2 by
      rwa [mul_div_assoc])
    linarith
  have hbound : exp ((6*M+10)*S n*G n) ≤ (t n:ℝ)/8 := by
    have H : exp ((6*M+10)*S n*G n + S n) ≤ exp (log n/2) := by
      apply Real.exp_le_exp.mpr
      dsimp [C] at hsm'
      nlinarith
    have H' : exp (log n/2) ≤ (n:ℝ)/8 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
      calc
        _ ≤ exp (log n/2)*exp (log n/2) := by
          gcongr
          convert hE using 1
          congr 1
          ring
        _ = _ := by rw [← Real.exp_add,show log (n:ℝ)/2+log n/2=log n by ring,Real.exp_log hn0]
    rw [Real.exp_add] at H
    have H'' := (le_div_iff₀ (exp_pos (S n))).mpr (H.trans H')
    calc
      _ ≤ (n:ℝ)/8 / exp (S n) := H''
      _ = (n:ℝ)*exp (-S n)/8 := by rw [Real.exp_neg]; ring
      _ ≤ _ := by linarith
  have hdiv := excess_div_lower (t n) (by exact_mod_cast ht8)
  constructor
  · have H : (r n:ℝ)*(T M S K n:ℝ) ≤ (t n/4:ℕ) := by
      refine hRT.trans ((Real.exp_le_exp.mpr ?_).trans (hbound.trans hdiv))
      nlinarith [mul_nonneg (show 0≤4*M+7 by linarith) (show 0≤S n*G n by positivity)]
    exact_mod_cast H
  · have H := hJRT.trans (hbound.trans hdiv)
    exact_mod_cast H

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase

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

theorem density_total_gate {S : ℕ→ℝ} {t : ℕ→ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-S n) ≤ t n)
    (hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0<t n/4 ∧ 4*n*(Nat.log 2 (4*n))^2 ≤ (t n/4)*D S n := by
  let C := 2/log (2:ℝ)
  have hC : 0<C := by dsimp [C]; positivity
  have H := tendsto_exp_atTop.comp (L_tendsto.const_mul_atTop (by norm_num : 0<(2:ℝ)))
  filter_upwards [ht,(excess_tendsto ht hsmall).eventually_ge_atTop 8,
    eventually_ge_atTop (4:ℕ),H.eventually_ge_atTop (32*C^2)] with n htn ht8 hn hE
  have ht8' : 8≤t n := by exact_mod_cast ht8
  have hmod := excess_div_lower (t n) ht8'
  have hD : exp (S n+4*L n)≤(D S n:ℝ) := Nat.le_ceil _
  have hLog := log2_bound n hn
  have hLog' : (Nat.log 2 (4*n):ℝ)^2 ≤ (C*exp (L n))^2 := by gcongr
  have hleft : 4*(n:ℝ)*(Nat.log 2 (4*n):ℝ)^2 ≤ (n:ℝ)*exp (4*L n)/8 := by
    calc
      _ ≤ 4*(n:ℝ)*(C*exp (L n))^2 := by gcongr
      _ = 4*(n:ℝ)*C^2*exp (2*L n) := by
        rw [show (2:ℝ)*L n = ((2:ℕ):ℝ)*L n by norm_num,Real.exp_nat_mul]
        ring
      _ ≤ 4*(n:ℝ)*(exp (2*L n)/32)*exp (2*L n) := by
        gcongr
        simp only [Function.comp_apply] at hE
        linarith
      _ = (n:ℝ)*exp (4*L n)/8 := by
        rw [show (4:ℝ)*L n = 2*L n+2*L n by ring,Real.exp_add]
        ring
  have hright : (n:ℝ)*exp (4*L n)/8 ≤ ((t n/4:ℕ):ℝ)*(D S n:ℝ) := by
    calc
      _ = (n:ℝ)*exp (-S n)/8*exp (S n+4*L n) := by
        rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
        congr 3
        ring
      _ ≤ (t n:ℝ)/8 * exp (S n+4*L n) := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨by omega,?_⟩
  exact_mod_cast hleft.trans hright

def PublishedPrimeBand : Prop := ∃ c : ℝ, 0<c ∧ ∀ᶠ P:ℕ in atTop,
    c*Real.sqrt (P:ℝ) ≤ ((Nat.primeCounting' (2*P)-Nat.primeCounting' P:ℕ):ℝ)

theorem lb_primeband (M : ℝ) (hM : 0<M) {S : ℕ→ℝ} (hS : Tendsto S atTop atTop)
    (bands : PublishedPrimeBand) :
    ∀ᶠ n in atTop, ∀ P : ℕ, y M S n ≤ P →
      lb M S n ≤ Nat.primeCounting' (2*P)-Nat.primeCounting' P := by
  obtain ⟨c,hc,hbands⟩ := bands
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hbands
  have H := hS.const_mul_atTop (show 0<M/2 by positivity)
  have H' := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)
  filter_upwards [H'.eventually (gt_mem_nhds (by positivity : 0<c^2/2)),
    (y_tendsto M hM hS).eventually_ge_atTop (Y:ℝ),
    floor_exp_lower (fun n => M*S n) (hS.const_mul_atTop hM)] with n hsmall hcut hcutlow
  intro P hP
  have hsmall' : exp (-(M*S n/2)) ≤ c^2/2 := by
    simp only [Function.comp_apply] at hsmall
    convert hsmall.le using 1
    congr 1
    ring
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)] at hsmall'
  have hpow : (exp (M*S n/4))^2 ≤ c^2*(y M S n:ℝ) := by
    calc
      _ = exp (M*S n/2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
        ring
      _ ≤ (c^2/2*exp (M*S n/2))*exp (M*S n/2) := by
        have h := mul_le_mul_of_nonneg_right hsmall' (exp_pos (M*S n/2)).le
        simpa using h
      _ = c^2*(exp (M*S n)/2) := by
        rw [show c^2 / 2 * exp (M*S n/2) * exp (M*S n/2) = c^2/2*(exp (M*S n/2)*exp (M*S n/2)) by ring,
          ← Real.exp_add,show M*S n/2 + M*S n/2 = M*S n by ring]
        ring
      _ ≤ _ := by
        change c^2*(exp (M*S n)/2) ≤ c^2*(⌊exp (M*S n)⌋₊:ℝ)
        gcongr
  have hP' : (y M S n:ℝ) ≤ P := by exact_mod_cast hP
  have hLB : (lb M S n:ℝ) ≤ exp (M*S n/4) := Nat.floor_le (by positivity)
  have hsquare : (lb M S n:ℝ)^2 ≤ (c*Real.sqrt (P:ℝ))^2 := by
    calc
      _ ≤ (exp (M*S n/4))^2 := by gcongr
      _ ≤ c^2*(y M S n:ℝ) := hpow
      _ ≤ c^2*(P:ℝ) := by gcongr
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hsqrt : (lb M S n:ℝ) ≤ c*Real.sqrt (P:ℝ) := by
    nlinarith [Real.sqrt_nonneg (P:ℝ),mul_nonneg hc.le (Real.sqrt_nonneg (P:ℝ))]
  have hYP : Y ≤ P := (by exact_mod_cast hcut : Y≤y M S n).trans hP
  exact_mod_cast hsqrt.trans (hY P hYP)

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase

theorem finite_moment_prod_le {y : ℕ} {z : ℝ} (hz : 1≤z) :
    (∏ p ∈ y.primesLE, (1+(z-1)/(p:ℝ))) ≤ exp ((z-1)*(∑ p ∈ y.primesLE, (1:ℝ)/(p:ℝ))) := by
  calc
    _ ≤ ∏ p ∈ y.primesLE, exp ((z-1)/(p:ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hpp : 0<(p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
        have hz' : 0≤z-1 := by linarith
        positivity
      · intro p hp
        linarith [Real.add_one_le_exp ((z-1)/(p:ℝ))]
    _ = _ := by
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring

theorem moment_normalized {S H z : ℕ→ℝ} {Y K : ℕ→ℕ}
    (hS : Tendsto S atTop atTop)
    (hz : ∀ᶠ n in atTop, 1≤z n)
    (hH : ∀ᶠ n in atTop, ∑ p ∈ (Y n).primesLE, (1:ℝ)/(p:ℝ) ≤ H n)
    {c : ℝ} (hc : 0<c)
    (hpen : ∀ᶠ n in atTop, S n+(z n-1)*H n-((K n+1:ℕ):ℝ)*log (z n) ≤ -c*S n) :
    Tendsto (fun n => exp (S n)*(∏ p ∈ (Y n).primesLE, (1+(z n-1)/(p:ℝ)))/(z n)^(K n+1))
      atTop (𝓝 0) := by
  have Hlim := tendsto_exp_atBot.comp (hS.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hlim ?_ ?_
  · filter_upwards [hz] with n hn
    have hz' : 0≤z n-1 := by linarith
    have hp : 0≤∏ p ∈ (Y n).primesLE, (1+(z n-1)/(p:ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp0 : 0<(p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      positivity
    positivity
  · filter_upwards [hz,hH,hpen] with n hn hh hpen
    have hzn : 0<z n := by linarith
    have hprod := (finite_moment_prod_le hn (y := Y n)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by linarith)))
    have hpow : (z n)^(K n+1) = exp (((K n+1:ℕ):ℝ)*log (z n)) := by
      rw [← Real.rpow_natCast (z n),Real.rpow_def_of_pos]
      · congr 1; ring
      · exact hzn
    calc
      _ ≤ exp (S n)*exp ((z n-1)*H n)/(z n)^(K n+1) := by gcongr
      _ = exp (S n+(z n-1)*H n-((K n+1:ℕ):ℝ)*log (z n)) := by
        rw [hpow,Real.exp_sub,Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hpen

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase

noncomputable def zHigh (ε : ℝ) (S : ℕ→ℝ) (n : ℕ) : ℝ :=
  exp ((1-ε/8)*log (S n/L n))
noncomputable def zLow (ε : ℝ) (S : ℕ→ℝ) (n : ℕ) : ℝ :=
  exp ((1-ε/8)*log (S n))

theorem high_penalty {S : ℕ→ℝ} {u : ℕ→ℕ} (ε C : ℝ) (he : 0<ε) (he' : ε<1)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hu : ∀ᶠ n in atTop, (1+ε/2)*R (S n) (L n) ≤ ((u n+1:ℕ):ℝ)) :
    ∀ᶠ n in atTop, 1≤zHigh ε S n ∧
      S n+(zHigh ε S n-1)*(L n+C)-((u n+1:ℕ):ℝ)*log (zHigh ε S n) ≤ -(ε/8)*S n := by
  have H := tendsto_exp_atBot.comp ((tendsto_log_atTop.comp hSL).const_mul_atTop_of_neg (show -(ε/8)<0 by linarith))
  filter_upwards [hSL.eventually_ge_atTop 2,L_tendsto.eventually_ge_atTop (max 1 |C|),
    hS.eventually_ge_atTop 1,hu,H.eventually (gt_mem_nhds (show 0<ε/16 by positivity))] with n hq hL hs hu hw
  simp only [Function.comp_apply] at hw
  have hL1 : 1≤L n := (le_max_left _ _).trans hL
  have hL0 : 0<L n := by linarith
  have hC : |C|≤L n := (le_max_right _ _).trans hL
  have hH : 0≤L n+C := by linarith [neg_abs_le C]
  have hH2 : L n+C≤2*L n := by linarith [le_abs_self C]
  have hq0 : 0<S n/L n := by linarith
  have hqlog : 0<log (S n/L n) := log_pos (by linarith)
  have he0 : 0≤1-ε/8 := by linarith
  have hz : 1≤zHigh ε S n := by
    apply Real.one_le_exp
    positivity
  have hzq : zHigh ε S n ≤ ε/16 * (S n/L n) := by
    unfold zHigh
    calc
      _ = (S n/L n)*exp (-(ε/8)*log (S n/L n)) := by
        rw [show (1-ε/8)*log (S n/L n) = log (S n/L n)+(-(ε/8)*log (S n/L n)) by ring,
          Real.exp_add,Real.exp_log hq0]
      _ ≤ _ := by
        simpa [mul_comm] using (mul_le_mul_of_nonneg_left hw.le hq0.le)
  have hcost : (zHigh ε S n-1)*(L n+C) ≤ ε/8*S n := by
    calc
      _ ≤ (ε/16*(S n/L n))*(2*L n) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have hU : (1+ε/2)*S n ≤ ((u n+1:ℕ):ℝ)*log (S n/L n) := by
    unfold R at hu
    rw [← mul_div_assoc,div_le_iff₀ hqlog] at hu
    exact hu
  have hpen : (1+ε/4)*S n ≤ ((u n+1:ℕ):ℝ)*log (zHigh ε S n) := by
    unfold zHigh
    rw [Real.log_exp]
    have J := mul_le_mul_of_nonneg_left hU he0
    have Hε : (1+ε/4) ≤ (1-ε/8)*(1+ε/2) := by
      nlinarith [mul_nonneg he.le (show 0≤1-ε by linarith)]
    have J' := mul_le_mul_of_nonneg_right Hε (show 0≤S n by linarith)
    linarith [show (1-ε/8)*((1+ε/2)*S n) = ((1-ε/8)*(1+ε/2))*S n by ring,
      show (1-ε/8)*(((u n+1:ℕ):ℝ)*log (S n/L n)) = ((u n+1:ℕ):ℝ)*((1-ε/8)*log (S n/L n)) by ring]
  exact ⟨hz,by linarith⟩

theorem low_penalty {S : ℕ→ℝ} {K : ℕ→ℕ} (ε C : ℝ) (he : 0<ε) (he' : ε<1)
    (hS : Tendsto S atTop atTop)
    (hK : ∀ᶠ n in atTop, (1+ε/2)*(S n/log (S n)) ≤ ((K n+1:ℕ):ℝ)) :
    ∀ᶠ n in atTop, 1≤zLow ε S n ∧
      S n+(zLow ε S n-1)*(log (S n)+C)-((K n+1:ℕ):ℝ)*log (zLow ε S n) ≤ -(ε/8)*S n := by
  have hlog := tendsto_log_atTop.comp hS
  have H := (isLittleO_rpow_exp_atTop (1:ℝ)).tendsto_div_nhds_zero
  have H1 : Tendsto (fun x : ℝ => x / exp x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using H
  have H2 := H1.comp (hlog.const_mul_atTop (show 0<ε/8 by positivity))
  have H3 := H2.const_mul (8/ε:ℝ)
  simp only [mul_zero] at H3
  have H4 : Tendsto (fun n => log (S n)*exp (-(ε/8)*log (S n))) atTop (𝓝 0) := by
    convert H3 using 1
    funext n
    simp only [Function.comp_apply]
    rw [show -(ε/8)*log (S n) = -(ε/8*log (S n)) by ring,Real.exp_neg]
    field_simp
  filter_upwards [hS.eventually_ge_atTop 2,hlog.eventually_ge_atTop (max 1 |C|),
    hK,H4.eventually (gt_mem_nhds (show 0<ε/16 by positivity))] with n hs hL hK hw
  have hs0 : 0<S n := by linarith
  have hlog0 : 0<log (S n) := log_pos (by linarith)
  have hC : |C|≤log (S n) := (le_max_right _ _).trans hL
  have hH : 0≤log (S n)+C := by linarith [neg_abs_le C]
  have hH2 : log (S n)+C≤2*log (S n) := by linarith [le_abs_self C]
  have he0 : 0≤1-ε/8 := by linarith
  have hz : 1≤zLow ε S n := by
    apply Real.one_le_exp
    positivity
  have hzq : zLow ε S n = S n*exp (-(ε/8)*log (S n)) := by
    unfold zLow
    rw [show (1-ε/8)*log (S n) = log (S n)+(-(ε/8)*log (S n)) by ring,
      Real.exp_add,Real.exp_log hs0]
  have hcost : (zLow ε S n-1)*(log (S n)+C) ≤ ε/8*S n := by
    calc
      _ ≤ (zLow ε S n)*(2*log (S n)) := by gcongr; linarith
      _ = 2*S n*(log (S n)*exp (-(ε/8)*log (S n))) := by rw [hzq]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hw.le (show 0≤2*S n by linarith)]
  have hU : (1+ε/2)*S n ≤ ((K n+1:ℕ):ℝ)*log (S n) := by
    rwa [← mul_div_assoc,div_le_iff₀ hlog0] at hK
  have hpen : (1+ε/4)*S n ≤ ((K n+1:ℕ):ℝ)*log (zLow ε S n) := by
    unfold zLow
    rw [Real.log_exp]
    have J := mul_le_mul_of_nonneg_left hU he0
    have Hε : (1+ε/4) ≤ (1-ε/8)*(1+ε/2) := by
      nlinarith [mul_nonneg he.le (show 0≤1-ε by linarith)]
    have J' := mul_le_mul_of_nonneg_right Hε (show 0≤S n by linarith)
    linarith [show (1-ε/8)*((1+ε/2)*S n) = ((1-ε/8)*(1+ε/2))*S n by ring,
      show (1-ε/8)*(((K n+1:ℕ):ℝ)*log (S n)) = ((K n+1:ℕ):ℝ)*((1-ε/8)*log (S n)) by ring]
  exact ⟨hz,by linarith⟩

end Erdos983Intermediate.Phase

namespace Erdos983Intermediate.Phase

def PublishedMertensUpper : Prop :=
  ∃ C : ℝ, ∀ᶠ Y : ℕ in atTop,
    ∑ p ∈ Y.primesLE, (1:ℝ)/(p:ℝ) ≤ log (log Y) + C

theorem high_moment_normalized {S : ℕ→ℝ} {u : ℕ→ℕ} (ε : ℝ) (he : 0<ε) (he' : ε<1)
    (hS : Tendsto S atTop atTop)
    (hSL : Tendsto (fun n => S n/L n) atTop atTop)
    (hu : ∀ᶠ n in atTop, (1+ε/2)*R (S n) (L n) ≤ ((u n+1:ℕ):ℝ))
    (hm : PublishedMertensUpper) :
    Tendsto (fun n => exp (S n)*(∏ p ∈ n.primesLE, (1+(zHigh ε S n-1)/(p:ℝ)))/(zHigh ε S n)^(u n+1))
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hm
  have H := high_penalty ε C he he' hS hSL hu
  apply moment_normalized (H := fun n => L n+C) (c := ε/8) hS (H.mono fun _ h => h.1)
  · exact hC
  · positivity
  · exact H.mono fun _ h => h.2

theorem low_moment_normalized {S : ℕ→ℝ} {K : ℕ→ℕ} (ε M : ℝ) (he : 0<ε) (he' : ε<1)
    (hM : 0<M) (hS : Tendsto S atTop atTop)
    (hK : ∀ᶠ n in atTop, (1+ε/2)*(S n/log (S n)) ≤ ((K n+1:ℕ):ℝ))
    (hm : PublishedMertensUpper) :
    Tendsto (fun n => exp (S n)*(∏ p ∈ (y M S n).primesLE, (1+(zLow ε S n-1)/(p:ℝ)))/(zLow ε S n)^(K n+1))
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hm
  have H := low_penalty ε (log M+C) he he' hS hK
  apply moment_normalized (H := fun n => log (S n)+(log M+C)) (c := ε/8) hS (H.mono fun _ h => h.1)
  · obtain ⟨Y,hY⟩ := eventually_atTop.mp hC
    filter_upwards [(y_tendsto M hM hS).eventually_ge_atTop (Y:ℝ),y_loglog_upper M hM hS] with n hn hlog
    have H' := hY (y M S n) (by exact_mod_cast hn)
    linarith
  · positivity
  · exact H.mono fun _ h => h.2

end Erdos983Intermediate.Phase
