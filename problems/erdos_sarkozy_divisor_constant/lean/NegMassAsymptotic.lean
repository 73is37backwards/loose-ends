module
public import problems.erdos_sarkozy_divisor_constant.lean.NegParameterBasics
public import problems.erdos_sarkozy_divisor_constant.lean.NegGoodCounts
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The good-cofactor count bounds, with the finite sieve lower estimate as
an explicit intermediate hypothesis; the estimate is subsequently discharged. -/
theorem neg_good_uniform_from_rough
    (hrough:∃ c:ℝ,0<c ∧ ∀ᶠ X:ℕ in atTop,
      ∀ j∈negParamJ X,∀ N:ℕ,0<N→N≤X→log (X:ℝ)-5*negS j≤log (N:ℝ)→
        2≤negParamY j ∧ negParamY j≤N ∧
          c*(N:ℝ)/log (negParamY j:ℝ)≤((roughSquarefreeSet N (negParamY j)).card:ℝ)) :
    ∃ c d:ℝ,0<c ∧ 0<d ∧ ∀ᶠ X:ℕ in atTop,
      ∀ j∈negParamJ X,∀ N:ℕ,0<N→N≤X→log (X:ℝ)-5*negS j≤log (N:ℝ)→
      c*(N:ℝ)/negS j≤(((Icc 1 N).filter (NegCofactorGood (negParamC X) (negParamB X) j)).card:ℝ) ∧
      (((Icc 1 N).filter (NegCofactorGood (negParamC X) (negParamB X) j)).card:ℝ)≤d*(N:ℝ)/negS j := by
  obtain ⟨c,hc,hr⟩:=hrough
  obtain ⟨K,hK,hbad⟩:=neg_bin_bad_mean publishedMertens_proved
  obtain ⟨d,hd,hupper⟩:=neg_profile_bad_mean publishedMertens_proved
  refine ⟨c/4,d,by positivity,hd,?_⟩
  filter_upwards [hr,ell_top.eventually_ge_atTop (exp 2),ell_top.eventually_ge_atTop (4*K/c)] with X hrX hLX hLK
  intro j hj N hN hNX hRange
  let L:=ell X
  let C:=negParamC X
  let B:=negParamB X
  let S:=negS j
  let y:=negParamY j
  have hL:0<L:=(exp_pos _).trans_le hLX
  have hL1:1≤L:=by linarith [add_one_le_exp (2:ℝ)]
  have hN0:(0:ℝ)<N:=by exact_mod_cast hN
  obtain ⟨hC,hW,hCL,_⟩:=neg_param_C_bounds hLX
  have hC0:0<C:=by linarith
  have hW0:0<log C:=by linarith
  have hCsq:C^2=L:=sq_sqrt hL.le
  have hB:= (neg_param_B_bounds hLX).1
  have hS0:0<S:=negS_pos j
  obtain ⟨hy2,hyN,hR⟩:=hrX j hj N hN hNX hRange
  have hY:=neg_param_Y_bounds (j:=j)
  have hyLog:0<log (y:ℝ):=log_pos (by exact_mod_cast (show 1<y by omega))
  have hlog2:0<log (2:ℝ):=log_pos (by norm_num)
  have hlog2half:(1:ℝ)/2≤log 2:=by
    have H:=one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at H ⊢
    exact H
  have hpow : L^4≤(2:ℝ)^(B+1):=by
    have H:C^8≤(2:ℝ)^(B+1):=by
      apply (log_le_log_iff (by positivity : 0<C^8) (by positivity : 0<(2:ℝ)^(B+1))).mp
      rw [log_pow,log_pow]
      push_cast
      have H1:8*log C≤((B:ℝ)+1)/2:=by change 16*log C≤(B:ℝ) at hB; linarith
      have H2:((B:ℝ)+1)/2≤((B:ℝ)+1)*log 2:=by
        nlinarith [mul_le_mul_of_nonneg_left hlog2half (show 0≤(B:ℝ)+1 by positivity)]
      linarith
    rw [←hCsq,←pow_mul]
    norm_num at H ⊢
    exact H
  have hbins:((negBin C X+1:ℕ):ℝ)≤2*L:=by
    have H:((negBin C X:ℕ):ℝ)≤L/log C:=Nat.floor_le (div_nonneg hL.le hW0.le)
    have J:L/log C≤L:=div_le_self hL.le hW
    push_cast
    linarith
  let e:=K*C*(N:ℝ)/((2:ℝ)^(B+1)*log (y:ℝ))
  have he:∀i:ℕ,(((Icc 1 N).filter (fun a=>(∀p∈a.primeFactors,y<p) ∧
    B+1≤(a.primeFactors.filter (fun p=>negBin C p=i)).card)).card:ℝ)≤e:=fun i=>hbad hy2 hyN hC i (B+1)
  have Hgood:=neg_good_count_lower hC hNX (j:=j) (y:=y) (B:=B) (by rfl) hy2 he
  have hnum : K*C*((negBin C X+1:ℕ):ℝ)≤(c/2)*(2:ℝ)^(B+1):=by
    have h1:K*C*((negBin C X+1:ℕ):ℝ)≤2*K*L^2:=by
      have H:=mul_le_mul (mul_le_mul_of_nonneg_left hCL hK.le) hbins (by positivity : 0≤((negBin C X+1:ℕ):ℝ)) (by positivity : 0≤K*L)
      nlinarith only [H]
    have h2:4*K≤c*L:=(div_le_iff₀ hc).mp hLK |>.trans_eq (mul_comm _ _)
    have h3:2*K*L^2≤(c/2)*L^4:=by
      have H:=mul_le_mul_of_nonneg_right h2 (show 0≤L^2/2 by positivity)
      have J:L^3≤L^4:=by simpa [pow_succ] using (le_mul_of_one_le_right (show 0≤L^3 by positivity) hL1)
      have J':(c/2)*L^3≤(c/2)*L^4:=mul_le_mul_of_nonneg_left J (by positivity)
      nlinarith only [H,J']
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  have herr:((negBin C X+1:ℕ):ℝ)*e≤(c/2)*(N:ℝ)/log (y:ℝ):=by
    have h1 : K*C*((negBin C X+1:ℕ):ℝ)/(2:ℝ)^(B+1)≤c/2:=
      (div_le_iff₀ (by positivity)).mpr hnum
    calc
      _ = (K*C*((negBin C X+1:ℕ):ℝ)/(2:ℝ)^(B+1))*((N:ℝ)/log (y:ℝ)) := by dsimp [e]; ring
      _≤(c/2)*((N:ℝ)/log (y:ℝ)):=mul_le_mul_of_nonneg_right h1 (by positivity)
      _=_:=by ring
  have hR':c*(N:ℝ)/log (y:ℝ)≤((roughSquarefreeSet N y).card:ℝ):=hR
  have hlow:(c/2)*(N:ℝ)/log (y:ℝ)≤(((Icc 1 N).filter (NegCofactorGood C B j)).card:ℝ):=by
    have H:(c/2)*(N:ℝ)/log (y:ℝ)=c*(N:ℝ)/log (y:ℝ)-(c/2)*(N:ℝ)/log (y:ℝ):=by ring
    rw [H]
    exact (sub_le_sub hR' herr).trans Hgood
  have hhi:(((Icc 1 N).filter (NegCofactorGood C B j)).card:ℝ)≤d*(N:ℝ)/log (y:ℝ):=by
    have H:=hupper hy2 hyN (∅:Finset ℕ) 0
    simp only [inter_empty,card_empty,zero_le,and_true,sum_empty,exp_zero,mul_one,pow_zero,one_mul] at H
    exact (by exact_mod_cast neg_good_count_upper (N:=N) (C:=C) (B:=B) (j:=j) (y:=y) (by rfl) hy2 :
      (((Icc 1 N).filter (NegCofactorGood C B j)).card:ℝ)≤(((Icc 1 N).filter (fun a=>∀p∈a.primeFactors,y<p)).card:ℝ)).trans H
  constructor
  · calc
      _=(c/2)*(N:ℝ)/(2*S):=by ring
      _≤(c/2)*(N:ℝ)/log (y:ℝ):=div_le_div_of_nonneg_left (by positivity) hyLog hY.2.2
      _≤_:=hlow
  · exact hhi.trans (div_le_div_of_nonneg_left (by positivity) hS0 hY.2.1)

#print axioms neg_good_uniform_from_rough
end ErdosSarkozySharp
