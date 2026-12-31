module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellGroups
public import problems.erdos_sarkozy_divisor_constant.lean.PrimeCut
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- Single scalar estimate from the grouped finite divisor amplifier. -/
def ShellLogBound (B K s₀:ℝ) : Prop :=
  ∀ᶠ n:ℕ in atTop, ∀ A:Set ℕ, 2*exp 2<H A n → ∀ s:ℝ,0<s→s≤s₀→
    0<D A n ∧
    log (H A n)-log (2*(shellCount n:ℝ))-log 8+
      (log (H A n)-log (2*(shellCount n:ℝ))-log 2-(B+K/s))/s≤log (D A n:ℝ)

theorem shell_count_bound : ∃ C>0, ∀ᶠ n:ℕ in atTop,
    0<ell n ∧ (shellCount n:ℝ)≤C*ell n := by
  let C:=1/log 2+3
  have hc:0<log (2:ℝ):=log_pos (by norm_num)
  have hc':0<C:=by dsimp [C]; positivity
  refine ⟨C,hc',?_⟩
  filter_upwards [ell_top.eventually_ge_atTop 1,eventually_ge_atTop (3:ℕ)] with n hn hn3
  have hlog:0<log (n:ℝ):=log_pos (by exact_mod_cast (show 1<n by omega))
  let t:ℕ:=⌊log (n:ℝ)⌋₊
  let j:ℕ:=Nat.log 2 t
  have ht:0<t:=by
    have H:=exp_le_exp.mpr hn
    rw [show ell n=log (log (n:ℝ)) from rfl,exp_log hlog] at H
    exact Nat.floor_pos.mpr ((one_le_exp (by norm_num)).trans H)
  have hp:(2:ℝ)^j≤log (n:ℝ):=by
    have hnat:2^j≤t:=Nat.pow_log_le_self _ ht.ne'
    have hcast:(2:ℝ)^j≤(t:ℝ):=by exact_mod_cast hnat
    exact hcast.trans (Nat.floor_le hlog.le)
  have hj:=log_le_log (by positivity : 0<(2:ℝ)^j) hp
  rw [log_pow] at hj
  have hj':(j:ℝ)≤ell n/log 2:=(le_div_iff₀ hc).mpr (by simpa [ell] using hj)
  refine ⟨by linarith,?_⟩
  change ((j+3:ℕ):ℝ)≤C*ell n
  push_cast
  dsimp [C]
  rw [add_mul,one_div_mul_eq_div]
  linarith [hj',mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤3)]

theorem shell_log_count_bound : ∃ C:ℝ, ∀ᶠ n:ℕ in atTop,
    log (2*(shellCount n:ℝ))≤log (ell n)+C := by
  obtain ⟨c,hc,h⟩:=shell_count_bound
  refine ⟨log (2*c),?_⟩
  filter_upwards [h] with n hn
  have hpos:0<shellCount n:=by simp [shellCount]
  have H := log_le_log (show 0<2*(shellCount n:ℝ) by positivity)
    (show 2*(shellCount n:ℝ)≤(2*c)*ell n by nlinarith [hn.2])
  rw [log_mul (by positivity : 2*c≠0) hn.1.ne'] at H
  linarith

theorem same_cutoff_original_of_log_bound {B K s₀:ℝ} (hs₀:0<s₀)
    (hbound:ShellLogBound B K s₀) {ε ω:ℝ} (hε:0<ε) (hω:0<ω) :
    ∀ᶠ n:ℕ in atTop,∀ A:Set ℕ, (ell n)^(1+ε)<H A n →
      ω*H A n<(D A n:ℝ) := by
  let s:=min (s₀/2) (ε/2)
  have hs:0<s:=lt_min (by positivity) (by positivity)
  have hss₀:s≤s₀:=(min_le_left _ _).trans (by linarith)
  have hsε:s<ε:=(min_le_right _ _).trans_lt (by linarith)
  have hcoef:0<ε/s-1:=by
    have H:1<ε/s:=(lt_div_iff₀ hs).mpr (by simpa using hsε)
    linarith
  obtain ⟨C,hcount⟩:=shell_log_count_bound
  let W := C+log 8+(C+log 2+B+K/s)/s
  have ht : Tendsto (fun n:ℕ=>log (ell n)) atTop atTop := Real.tendsto_log_atTop.comp ell_top
  have hT := ht.eventually_gt_atTop ((log ω+W)/(ε/s-1))
  have hE := ell_top.eventually_gt_atTop (max 1 (2*exp 2))
  filter_upwards [hbound,hcount,hT,hE] with n hn hc hT hE
  intro A hH
  have hL:1<ell n:=(le_max_left _ _).trans_lt hE
  have hH0:0<H A n:=(Real.rpow_pos_of_pos (by linarith) _).trans hH
  have hLle:(ell n:ℝ)≤(ell n)^(1+ε):=by
    conv_lhs => rw [←Real.rpow_one (ell n)]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  have hHbig:2*exp 2<H A n:=(le_max_right _ _).trans_lt (hE.trans_le (hLle.trans hH.le))
  obtain ⟨hD,hg⟩:=hn A hHbig s hs hss₀
  have hlogH:=log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hH
  rw [log_rpow (by linarith : 0<ell n)] at hlogH
  have hmargin:log ω+W<(ε/s-1)*log (ell n):=by
    have HH:((log ω+W)/(ε/s-1))<log (ell n):=hT
    exact (div_lt_iff₀ hcoef).mp HH |>.trans_le (by rw [mul_comm])
  have hstep : log (H A n)-log (ell n)-C-log 8+
       (log (H A n)-log (ell n)-C-log 2-(B+K/s))/s ≤ log (D A n:ℝ) := by
    refine le_trans ?_ hg
    have H := div_le_div_of_nonneg_right (show log (H A n)-log (ell n)-C-log 2-(B+K/s)≤log (H A n)-log (2*(shellCount n:ℝ))-log 2-(B+K/s) by linarith) hs.le
    linarith
  have hcalc:log ω+log (H A n)<log (D A n:ℝ):=by
    have H: (1+ε)*log (ell n)/s≤log (H A n)/s:=div_le_div_of_nonneg_right hlogH.le hs.le
    have he: ((1+ε)*log (ell n))/s-log (ell n)/s-log (ell n)=(ε/s-1)*log (ell n):=by ring
    dsimp [W] at hmargin
    rw [←he] at hmargin
    ring_nf at hstep hmargin H
    linarith
  apply (log_lt_log_iff (by positivity : 0<ω*H A n) (by exact_mod_cast hD)).mp
  rw [log_mul hω.ne' hH0.ne']
  exact hcalc

#print axioms same_cutoff_original_of_log_bound
end ErdosSarkozySharp
