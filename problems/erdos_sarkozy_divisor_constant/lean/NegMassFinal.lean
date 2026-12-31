module
public import problems.erdos_sarkozy_divisor_constant.lean.NegMassAsymptotic
public import problems.erdos_sarkozy_divisor_constant.lean.NegRoughAsymptotic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The selected finite family has harmonic mass at least a constant times
L log L, where L=log log X. Every estimate is discharged in Lean. -/
theorem neg_harmonic_uniform_lower : ∃ c:ℝ,0<c ∧ ∀ᶠ X:ℕ in atTop,
    c*ell X*log (ell X)≤H (↑(negFamily X (negParamC X) (negParamB X) (negParamJ X)):Set ℕ) X := by
  have hr:∃ c:ℝ,0<c ∧ ∀ᶠ X:ℕ in atTop,
      ∀ j∈negParamJ X,∀ N:ℕ,0<N→N≤X→log (X:ℝ)-5*negS j≤log (N:ℝ)→
        2≤negParamY j ∧ negParamY j≤N ∧
          c*(N:ℝ)/log (negParamY j:ℝ)≤((roughSquarefreeSet N (negParamY j)).card:ℝ):=by
    obtain ⟨c,hc,h⟩:=neg_rough_uniform_lower
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with X hX
    exact fun j hj N hN hNX hRange=>hX j hj N ⟨hN,hNX,hRange⟩
  obtain ⟨c,d,hc,hd,hgood⟩:=neg_good_uniform_from_rough hr
  obtain ⟨K,hK,hpool⟩:=neg_pool_harmonic publishedMertens_proved
  have hl2:0<log (2:ℝ):=log_pos (by norm_num)
  have hl2U:log (2:ℝ)≤1:=by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨c/(256*log 2),by positivity,?_⟩
  filter_upwards [hgood,ell_top.eventually_ge_atTop (exp 2),ell_top.eventually_ge_atTop (32:ℝ),
    ell_top.eventually_ge_atTop (32*d/c),ell_top.eventually_ge_atTop (exp (4*K)),eventually_ge_atTop (3:ℕ)] with X hG hLexp hL32 hLd hLK hX
  let L:=ell X
  let C:=negParamC X
  let B:=negParamB X
  let J:=negParamJ X
  have hL0:0<L:=by linarith
  have hC:=neg_param_C_bounds hLexp
  have hCsq:C^2=L:=sq_sqrt hL0.le
  have hCL:C≤L/2:=by
    have H:0≤(C-2)^2:=sq_nonneg _
    have hC4:4≤C^2:=by linarith
    have hCpos:0<C:=by linarith [hC.1]
    have hC2:2≤C:=by nlinarith [hCsq,hL32]
    nlinarith [mul_nonneg hCpos.le (show 0≤C-2 by linarith),hCsq]
  have hlogL:0≤log L:=log_nonneg (by linarith)
  have hlogK:4*K≤log L:=by
    have H:=log_le_log (exp_pos _) hLK
    rwa [log_exp] at H
  have hJ: L/(8*log 2)≤(J.card:ℝ):=neg_param_J_card (by linarith)
  have hT:0<log (X:ℝ):=log_pos (by exact_mod_cast (show 1<X by omega))
  have hTexp:exp L=log (X:ℝ):=exp_log hT
  have hband:∀j∈J,c/32*log L≤∑a∈negFamily X C B {j},(1:ℝ)/(a:ℝ):=by
    intro j hj
    let S:=negS j
    have hS0:0<S:=negS_pos j
    have hSb:=neg_param_J_bounds hL0.le hj
    have hSl:L/4≤S:=by
      have H:=add_one_le_exp (L/4)
      linarith [hSb.1]
    have hz:1≤2*S/C:=by
      apply (le_div_iff₀ (show 0<C by linarith [hC.1])).mpr
      nlinarith
    have hS:2*log 2≤S:=by linarith
    have hXbig:log 2≤log (X:ℝ)-4*S:=by
      have hTbig:5*S≤log (X:ℝ):=by
        rw [←hTexp,show L=L/2+L/2 by ring,exp_add]
        have hE:5≤exp (L/2):=by linarith [add_one_le_exp (L/2)]
        exact mul_le_mul hE hSb.2 hS0.le (exp_pos _).le
      linarith
    have hlarge:d/S≤c/8:=by
      apply (div_le_iff₀ hS0).mpr
      have H:32*d≤c*L:=(div_le_iff₀ hc).mp hLd |>.trans_eq (mul_comm _ _)
      have H':c*(L/4)≤c*S:=mul_le_mul_of_nonneg_left hSl hc.le
      nlinarith
    have hpool':log L/4≤∑p∈negPool C j,(1:ℝ)/(p:ℝ):=by
      have H:=hpool hC.1 hz
      have he:log C=log L/2:=hC.2.2.2
      linarith
    have H:=neg_band_mass_from_counts (show 0<X by omega) hC.1 hz hc.le hS hXbig hlarge
      (fun N hN hNX hRange=>(hG j hj N (by omega) hNX hRange).1)
      (fun N hN hNX hRange=>(hG j hj N (by omega) hNX hRange).2) hpool'
    calc
      _ = c/8*(log L/4) := by ring
      _ ≤ _ := H
  have H:=neg_family_mass_lower J hband
  calc
    _ = L/(8*log 2)*(c/32*log L):=by ring
    _≤(J.card:ℝ)*(c/32*log L):=mul_le_mul_of_nonneg_right hJ (by positivity)
    _≤_:=H
#print axioms neg_harmonic_uniform_lower
end ErdosSarkozySharp
