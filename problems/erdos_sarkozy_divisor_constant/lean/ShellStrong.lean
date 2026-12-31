module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellScalar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- Optimization of the uniform shell inverse moment; K may be any number >1. -/
theorem same_cutoff_stronger_of_log_bound {B K s₀:ℝ} (hK:0<K) (hs₀:0<s₀)
    (hbound:ShellLogBound B K s₀) {a ω:ℝ} (ha:0<a) (haK:4*K<a^2) (hω:0<ω) :
    ∀ᶠ n:ℕ in atTop,∀ A:Set ℕ,
      ell n*exp (a*sqrt (log (ell n)))<H A n → ω*H A n<(D A n:ℝ) := by
  obtain ⟨C,hcount⟩:=shell_log_count_bound
  let c:=a^2/(4*K)-1
  let W:=(C+log 2+B)*a/(2*K)
  let V:=C+log 8+log ω
  have hc:0<c:=by
    dsimp [c]
    have H:1<a^2/(4*K):=(lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hv : Tendsto (fun n:ℕ=>sqrt (log (ell n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ell_top)
  have hevent := hv.eventually_gt_atTop (max 1 (max (2*K/(a*s₀)) ((|W|+|V|+1)/c)))
  have hE := ell_top.eventually_gt_atTop (max 1 (2*exp 2))
  filter_upwards [hbound,hcount,hevent,hE] with n hn hcount hevent hE
  intro A hH
  let v:=sqrt (log (ell n))
  have hv1:1<v:=(le_max_left _ _).trans_lt hevent
  have hv0:0<v:=by linarith
  have hL:1<ell n:=(le_max_left _ _).trans_lt hE
  have hL0:0<ell n:=by linarith
  have hvsq:v^2=log (ell n) :=sq_sqrt (log_nonneg hL.le)
  let s:=2*K/(a*v)
  have hs:0<s:=by dsimp [s]; positivity
  have hss₀:s≤s₀:=by
    have H:(2*K/(a*s₀))<v:=(le_max_right _ _).trans_lt hevent |> fun H=>(le_max_left _ _).trans_lt H
    have H':2*K<v*(a*s₀):=(div_lt_iff₀ (by positivity)).mp H
    exact (div_le_iff₀ (by positivity : 0<a*v)).mpr (by linarith [show v*(a*s₀)=s₀*(a*v) by ring])
  have hH0:0<H A n:=(mul_pos hL0 (exp_pos _)).trans hH
  have hLle:ell n≤ell n*exp (a*v):=le_mul_of_one_le_right hL0.le (one_le_exp (by positivity))
  have hHbig:2*exp 2<H A n:=(le_max_right _ _).trans_lt (hE.trans_le (hLle.trans hH.le))
  obtain ⟨hD,hg⟩:=hn A hHbig s hs hss₀
  have hlogH:=log_lt_log (mul_pos hL0 (exp_pos (a*v))) hH
  rw [log_mul hL0.ne' (exp_pos _).ne',log_exp] at hlogH
  have hmargin:V+W*v<c*v^2:=by
    have H:(|W|+|V|+1)/c<v:=(le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hevent)
    have H':|W|+|V|+1<v*c:=(div_lt_iff₀ hc).mp H
    have H'' := mul_lt_mul_of_pos_right H' hv0
    have hV:V≤|V| *v:= (le_abs_self V).trans (le_mul_of_one_le_right (abs_nonneg V) hv1.le)
    have hW:W*v≤|W| *v:=mul_le_mul_of_nonneg_right (le_abs_self W) hv0.le
    nlinarith
  have hstep : log (H A n)-log (ell n)-C-log 8+
       (log (ell n)+a*v-log (ell n)-C-log 2-(B+K/s))/s ≤ log (D A n:ℝ) := by
    refine le_trans ?_ hg
    have H := div_le_div_of_nonneg_right (show log (ell n)+a*v-log (ell n)-C-log 2-(B+K/s)≤log (H A n)-log (2*(shellCount n:ℝ))-log 2-(B+K/s) by linarith) hs.le
    linarith
  have heq : (log (ell n)+a*v-log (ell n)-C-log 2-(B+K/s))/s-log (ell n)
       = c*v^2-W*v := by
    rw [←hvsq]
    dsimp [s,c,W]
    field_simp [hK.ne',ha.ne',hv0.ne']
    ring
  have hcalc:log ω+log (H A n)<log (D A n:ℝ):=by
    dsimp [V] at hmargin
    linarith
  apply (log_lt_log_iff (by positivity : 0<ω*H A n) (by exact_mod_cast hD)).mp
  rw [log_mul hω.ne' hH0.ne']
  exact hcalc

#print axioms same_cutoff_stronger_of_log_bound
end ErdosSarkozySharp
