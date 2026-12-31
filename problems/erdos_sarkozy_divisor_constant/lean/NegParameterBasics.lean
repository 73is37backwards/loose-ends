module
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellCore
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

noncomputable def negParamC (X:ℕ):ℝ := sqrt (ell X)
noncomputable def negParamB (X:ℕ):ℕ := ⌈16*log (negParamC X)⌉₊
noncomputable def negParamJ (X:ℕ):Finset ℕ :=
  Icc ⌈ell X/(4*log 2)⌉₊ ⌊ell X/(2*log 2)⌋₊
noncomputable def negParamK (X:ℕ):ℕ := 2*⌈5*ell X⌉₊+1
noncomputable def negParamY (j:ℕ):ℕ := ⌊exp (2*negS j)⌋₊

theorem neg_param_C_bounds {X:ℕ} (hL:exp 2≤ell X) :
    1<negParamC X ∧ 1≤log (negParamC X) ∧ negParamC X≤ell X ∧
      log (negParamC X)=log (ell X)/2 := by
  have hL0:0<ell X:=(exp_pos _).trans_le hL
  have hL1:1<ell X:=(one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).trans_le hL
  have hpos:0<negParamC X:=sqrt_pos.2 hL0
  have hs : (negParamC X)^2=ell X:=sq_sqrt hL0.le
  have hC1:1<negParamC X:=by nlinarith [sqrt_nonneg (ell X)]
  have he:log (negParamC X)=log (ell X)/2 := by
    have H:=congrArg log hs
    rw [log_pow] at H;norm_num at H;linarith
  have hl1 : 1≤log (negParamC X) := by
    have H:=log_le_log (exp_pos _) hL
    rw [log_exp] at H
    rw [he];linarith
  exact ⟨hC1,hl1,by nlinarith,he⟩

theorem neg_param_B_bounds {X:ℕ} (hL:exp 2≤ell X) :
    16*log (negParamC X)≤(negParamB X:ℝ) ∧
      (negParamB X:ℝ)≤17*log (negParamC X) := by
  have hl := (neg_param_C_bounds hL).2.1
  constructor
  · exact Nat.le_ceil _
  · have H := Nat.ceil_lt_add_one (show 0≤16*log (negParamC X) by linarith)
    change (negParamB X:ℝ)<16*log (negParamC X)+1 at H
    linarith

theorem neg_param_J_bounds {X:ℕ} (hL:0≤ell X) {j:ℕ} (hj:j∈negParamJ X) :
    exp (ell X/4)≤negS j ∧ negS j≤exp (ell X/2) := by
  have hlog2:0<log (2:ℝ):=log_pos (by norm_num)
  have H := mem_Icc.mp hj
  have ha : ell X/(4*log 2)≤(j:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast H.1)
  have hb : (j:ℝ)≤ell X/(2*log 2):=(by exact_mod_cast H.2 : (j:ℝ)≤⌊ell X/(2*log 2)⌋₊).trans (Nat.floor_le (by positivity))
  have hS:log (negS j)=(j:ℝ)*log 2:=by unfold negS; rw [log_pow]
  have hs:0<negS j:=negS_pos j
  have hA:= (div_le_iff₀ (show 0<4*log (2:ℝ) by positivity)).mp ha
  have hB:= (le_div_iff₀ (show 0<2*log (2:ℝ) by positivity)).mp hb
  constructor
  · rw [←exp_log hs]; apply exp_le_exp.mpr; rw [hS]; linarith
  · nth_rw 1 [←exp_log hs]; apply exp_le_exp.mpr; rw [hS]; linarith

theorem neg_param_J_card {X:ℕ} (hL:8*log 2≤ell X) :
    ell X/(8*log 2)≤((negParamJ X).card:ℝ) := by
  have hlog2:0<log (2:ℝ):=log_pos (by norm_num)
  have hL0:0≤ell X:=by linarith
  let a:=⌈ell X/(4*log 2)⌉₊
  let b:=⌊ell X/(2*log 2)⌋₊
  have ha:(a:ℝ)<ell X/(4*log 2)+1:=Nat.ceil_lt_add_one (by positivity)
  have hb:ell X/(2*log 2)<(b:ℝ)+1:=Nat.lt_floor_add_one _
  have hdiff:2≤ell X/(4*log 2):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have heq:ell X/(2*log 2)=2*(ell X/(4*log 2)):=by ring
  have hab:a≤b := by
    have H:(a:ℝ)<(b:ℝ)+1:=by linarith
    have ht:a<b+1:=by exact_mod_cast H
    omega
  have hcard : ((negParamJ X).card:ℝ)=(b:ℝ)+1-a:=by
    unfold negParamJ
    rw [Nat.card_Icc]
    change ((b+1-a:ℕ):ℝ)=_
    rw [Nat.cast_sub (hab.trans (Nat.le_succ _)),Nat.cast_succ]
  rw [hcard]
  have heq2:ell X/(8*log 2)=(ell X/(4*log 2))/2:=by ring
  rw [heq2]
  linarith

theorem neg_param_K_bounds {X:ℕ} (hL:0≤ell X) : Odd (negParamK X) ∧
    10*ell X≤(negParamK X:ℝ)+1 ∧ (negParamK X:ℝ)+1≤10*ell X+4 := by
  have H := Nat.le_ceil (5*ell X)
  have J := Nat.ceil_lt_add_one (show 0≤5*ell X by positivity)
  unfold negParamK
  refine ⟨⟨⌈5*ell X⌉₊,?_⟩,?_,?_⟩
  · omega
  · push_cast; linarith
  · push_cast; linarith

theorem neg_param_Y_bounds {j:ℕ} : 2≤negParamY j ∧ negS j≤log (negParamY j:ℝ) ∧
    log (negParamY j:ℝ)≤2*negS j := by
  have hS:1≤negS j:=by unfold negS; exact one_le_pow₀ (by norm_num)
  have hE:2≤exp (2*negS j):=by linarith [add_one_le_exp (2*negS j)]
  have hy2:2≤negParamY j:=Nat.le_floor (by exact_mod_cast hE)
  have hy0:(0:ℝ)<negParamY j:=by exact_mod_cast (show 0<negParamY j by omega)
  have hfloor:exp (2*negS j)/2≤(negParamY j:ℝ):=by
    have H:=Nat.lt_floor_add_one (exp (2*negS j));change exp (2*negS j)<(negParamY j:ℝ)+1 at H;linarith
  have hlog := log_le_log (show 0<exp (2*negS j)/2 by positivity) hfloor
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hlog
  have hl2:log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨hy2,by linarith,?_⟩
  exact (log_le_log hy0 (Nat.floor_le (exp_pos _).le)).trans_eq (log_exp _)

#print axioms neg_param_J_card
#print axioms neg_param_K_bounds
#print axioms neg_param_Y_bounds
end ErdosSarkozySharp
