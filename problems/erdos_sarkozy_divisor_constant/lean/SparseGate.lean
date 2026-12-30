module
public import problems.erdos_sarkozy_divisor_constant.lean.SparseFinite
public import problems.erdos_sarkozy_divisor_constant.lean.ShiftedHarmonic
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Topology Classical

theorem lowerCut_top {θ:ℝ} (hθ:0<θ) : Tendsto (lowerCut θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (ell_top.const_mul_atTop hθ)))

theorem sparse_gate_of_weights {A:Set ℕ} (hA:Tendsto (H A) atTop atTop)
    {θ:ℝ}(hθ:0<θ)(hθ1:θ<1)
    (P:ℕ→Finset ℕ)(w:ℕ→ℕ→ℝ)
    (hparam:∀ᶠ n in atTop,1<n ∧ 1≤lowerCut θ n ∧ (lowerCut θ n)^8≤n ∧
      (∀p∈P n,Nat.Prime p) ∧ (∀p∈P n,0≤w n p∧w n p≤1) ∧
      (∑p∈P n,log (p:ℝ)*w n p)≤log (n:ℝ)/8 ∧
      ∀p∈P n,(1-θ)/2*ell n≤ampLog (P n) (w n) p)
    {C:ℝ}
    (hoff:∀ᶠ n in atTop, ∑p∈(lowerCut θ n).primesLE\P n,(1:ℝ)/p≤log (ell n)+C)
    (hall:∀ᶠ n in atTop, primeHarmonic (lowerCut θ n)≤θ*ell n+C) :
    ∀ᶠ n in atTop,∀ h:ℝ,θ/4*sqrt (ell n)<h→h/ell n<θ/4→
      h≤log (H A (lowerCut θ n))→ ((1-θ)/16)*h*ell n/log (2*ell n/h)≤log (D A n:ℝ) := by
  have hsqrt := Real.tendsto_sqrt_atTop.comp ell_top
  have hlogsmall : ∀ᶠ n in atTop, log (ell n)≤θ/64*sqrt (ell n) := by
    have hssqrt := Real.tendsto_sqrt_atTop.comp hsqrt
    filter_upwards [hssqrt.eventually_ge_atTop (256/θ),ell_top.eventually_gt_atTop 0] with n H hn
    change 256/θ≤sqrt (sqrt (ell n)) at H
    have hu : 0<sqrt (ell n) := Real.sqrt_pos.2 hn
    have hv : 0<sqrt (sqrt (ell n)) := Real.sqrt_pos.2 hu
    have Hlog := Real.log_le_sub_one_of_pos hv
    rw [Real.log_sqrt hu.le,Real.log_sqrt hn.le] at Hlog
    have Hscale := (div_le_iff₀ hθ).mp H
    have Hmul := mul_le_mul_of_nonneg_right Hscale hv.le
    have Hsq := congrArg (fun z:ℝ=>θ*z) (Real.sq_sqrt hu.le)
    nlinarith
  have hCsmall : ∀ᶠ n in atTop, C+2≤θ/64*sqrt (ell n) :=
    ((hsqrt.const_mul_atTop (show 0<θ/64 by positivity))).eventually_ge_atTop (C+2)
  have hsqrtlarge : ∀ᶠ n in atTop,4*log 2≤θ/4*sqrt (ell n) :=
    (hsqrt.const_mul_atTop (show 0<θ/4 by positivity)).eventually_ge_atTop (4*log 2)
  have hAllsmall : ∀ᶠ n in atTop, C+2≤(1-θ)*ell n :=
    (ell_top.const_mul_atTop (by linarith : 0<1-θ)).eventually_ge_atTop (C+2)
  have hHpos := (hA.comp (lowerCut_top hθ)).eventually_gt_atTop 0
  filter_upwards [hparam,hoff,hall,hlogsmall,hCsmall,hsqrtlarge,hAllsmall,hHpos,ell_top.eventually_gt_atTop 0] with n hp ho ha hlogs hCs hsqr hAs hHpos hn
  intro h hh hhl hH
  obtain ⟨hx,hy0,hy,hP,hw,hme,hlog⟩:=hp
  have hhl' : h<ell n := by
    have H := (div_lt_iff₀ hn).mp hhl
    nlinarith
  have hlow : ∑p∈(lowerCut θ n).primesLE\P n,1/((p:ℝ)-1)≤h/8 := by
    have H := shifted_harmonic_le ((lowerCut θ n).primesLE\P n) (N:=lowerCut θ n)
      (fun p hp=>⟨(Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.two_le,(Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1⟩)
    linarith
  have hAll : ∑p∈(lowerCut θ n).primesLE,1/((p:ℝ)-1)≤ell n := by
    have H := shifted_harmonic_le (lowerCut θ n).primesLE (N:=lowerCut θ n)
      (fun p hp=>⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩)
    unfold primeHarmonic at ha
    nlinarith
  have H := sparse_finite_gate (A:=A) (P n) (w n) hP hw hx hy0 hy hme hn
    (by linarith : 0<(1-θ)/2) (hsqr.trans hh.le) hhl' hH hHpos hlog hlow hAll
  convert H using 1; ring
#print axioms sparse_gate_of_weights
end ErdosSarkozySharp
