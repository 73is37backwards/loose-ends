module
public import problems.erdos_sarkozy_divisor_constant.lean.ProfileUpper
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

theorem profile_upper_sharp {a:ℝ} (ha:IsRoot a)
    (hH : ∀ ε:ℝ,0<ε→∀ c:ℝ,c<profileDelta a→∀ᶠ n in atTop,
      c*ell n ≤ log (H (ProfileSet a ε) n)) :
    ∀ b>sharpConstant a,∃ A:Set ℕ,Tendsto (H A) atTop atTop ∧ ∀ᶠ n in atTop,score A n<b := by
  intro b hb
  have hd := profileDelta_pos ha
  have hk := profileK_nonneg ha
  have hratio := profile_ratio ha
  have hb' : profileK a/(profileDelta a)^2 < b := hratio ▸ hb
  have hbpos : 0<b := lt_of_le_of_lt (div_nonneg hk (sq_nonneg _)) hb'
  have hgap : 0 < b*(profileDelta a)^2-profileK a := by
    have := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hb'
    linarith
  let ε := (b*(profileDelta a)^2-profileK a)/16
  have hε : 0<ε := by dsimp [ε]; positivity
  let c := sqrt ((profileK a+b*(profileDelta a)^2)/(2*b))
  have hc : 0<c := by dsimp [c]; apply sqrt_pos.2; positivity
  have hc2 : c^2=(profileK a+b*(profileDelta a)^2)/(2*b) := by dsimp [c]; apply sq_sqrt; positivity
  have hcEq : b*c^2=(profileK a+b*(profileDelta a)^2)/2 := by rw [hc2]; field_simp
  have hcLT : c<profileDelta a := by
    have hsq : c^2 < (profileDelta a)^2 := by
      apply lt_of_mul_lt_mul_left (a:=b) _ hbpos.le
      rw [hcEq]
      linarith
    nlinarith
  let A := ProfileSet a ε
  have hlarge : ∀ᶠ n in atTop,c*ell n ≤ log (H A n) := hH ε hε c hcLT
  have hlim : Tendsto (H A) atTop atTop := by
    have hexp := Real.tendsto_exp_atTop.comp (ell_top.const_mul_atTop hc)
    apply tendsto_atTop_mono' atTop _ hexp
    filter_upwards [hlarge,ell_top.eventually_gt_atTop 0] with n hn hl
    have hpos : 0<H A n := by
      have hh := H_nonneg A n
      by_contra! h
      have hz : H A n=0 := le_antisymm h hh
      rw [hz, log_zero] at hn
      exact (not_le_of_gt (mul_pos hc hl)) hn
    change exp (c*ell n) ≤ H A n
    rwa [← Real.exp_log hpos, exp_le_exp]
  refine ⟨A,hlim,?_⟩
  have hscale : ∀ᶠ n in atTop, 1 < 2*ε*(ell n)^2 := by
    filter_upwards [ell_top.eventually_gt_atTop (1+1/(2*ε))] with n hn
    have hhpos : 0<1/(2*ε) := by positivity
    have hLp : 0<ell n := by linarith
    have h1 : 1<2*ε*ell n := by
      have hh : 1/(2*ε)<ell n := by linarith
      have := (div_lt_iff₀ (show 0<2*ε by positivity)).mp hh
      nlinarith
    have hL1 : 1<ell n := by linarith
    nlinarith [mul_lt_mul_of_pos_left hL1 (show 0<2*ε*ell n by positivity)]
  filter_upwards [hlarge,ell_top.eventually_gt_atTop 0,eventually_ge_atTop (2:ℕ),hscale] with n hn hl hn2 hsmall
  have hlogpos : 0<log (H A n) := (mul_pos hc hl).trans_le hn
  have hdl : log (D A n:ℝ) ≤ (profileK a+2*ε)*(ell n)^2+1 := by
    by_cases hz:D A n=0
    · simp [hz]
      positivity
    · have hpos : 0<(D A n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      exact (log_le_log hpos (profile_D_bound ha hε.le hn2)).trans_eq (log_exp _)
  have hden : 0<(log (H A n))^2 := sq_pos_of_pos hlogpos
  unfold score
  apply (div_lt_iff₀ hden).mpr
  have hsq : (c*ell n)^2 ≤ (log (H A n))^2 := pow_le_pow_left₀ (mul_nonneg hc.le hl.le) hn _
  have hbSq := mul_le_mul_of_nonneg_left hsq hbpos.le
  have hcEq2 : b*c^2 = profileK a+8*ε := by rw [hcEq]; dsimp [ε]; ring
  have hbc : b*(c*ell n)^2 = (profileK a+8*ε)*(ell n)^2 := by rw [mul_pow,← mul_assoc,hcEq2]
  rw [hbc] at hbSq
  nlinarith [mul_nonneg hε.le (sq_nonneg (ell n))]

#print axioms profile_upper_sharp
end ErdosSarkozySharp
