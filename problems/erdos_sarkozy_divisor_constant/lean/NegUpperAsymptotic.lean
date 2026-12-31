module
public import problems.erdos_sarkozy_divisor_constant.lean.NegParameterBasics
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellUpper
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

theorem neg_divisor_uniform_upper : ∃ K:ℝ,0<K ∧ ∀ᶠ X:ℕ in atTop,
    (D (↑(negFamily X (negParamC X) (negParamB X) (negParamJ X)):Set ℕ) X:ℝ)≤
      K*ell X*log (ell X) := by
  have hlog2:0<log (2:ℝ):=log_pos (by norm_num)
  let K:=1191+37*(1/log 2+1)
  have hK:0<K:=by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [ell_top.eventually_ge_atTop (exp 2)] with X hXl
  let L:=ell X
  let C:=negParamC X
  let B:=negParamB X
  let W:=log C
  have hL0:0<L:=(exp_pos _).trans_le hXl
  have hL1:1≤L:=(one_le_exp (by norm_num)).trans hXl
  obtain ⟨hC,hW,hCL,hWe⟩:=neg_param_C_bounds hXl
  have hW0:0<W:=by linarith
  have hWL:W≤L:=by
    have H:=log_le_sub_one_of_pos hL0
    change W=log L/2 at hWe
    linarith
  have hB := (neg_param_B_bounds hXl).2
  have hB' : (B:ℝ)≤17*W := hB
  have hbin0:0≤L/W:=by positivity
  have hbin : (negBin C X:ℝ)≤L/W := Nat.floor_le hbin0
  have hceilC : (⌈C⌉₊:ℝ)≤C+1 :=(Nat.ceil_lt_add_one (by linarith)).le
  have hceilW : (⌈W/log 2⌉₊:ℝ)≤W/log 2+1:=(Nat.ceil_lt_add_one (by positivity)).le
  have hsum : (⌈C⌉₊:ℝ)+1+2*B≤37*L:=by linarith
  have hceilW' : (⌈W/log 2⌉₊:ℝ)≤(1/log 2+1)*W := by
    have H:W/log (2:ℝ)+1≤(1/log 2+1)*W:=by ring_nf; linarith
    exact hceilW.trans H
  have hBcnt : (B:ℝ)*((negBin C X:ℝ)+1)≤34*L := by
    have H:=mul_le_mul hB' (show (negBin C X:ℝ)+1≤L/W+1 by linarith) (by positivity) (show 0≤17*W by positivity)
    have he:17*W*(L/W+1)=17*(L+W):=by field_simp [hW0.ne']
    rw [he] at H
    linarith
  have hBtwo : (2*(B:ℝ)+1)≤35*W :=by linarith
  have hpart : (B:ℝ)*((negBin C X:ℝ)+1)*(2*(B:ℝ)+1)≤1190*L*W := by
    have H:=mul_le_mul hBcnt hBtwo (by positivity) (show 0≤34*L by positivity)
    nlinarith only [H]
  have hpart2 : (⌈W/log 2⌉₊:ℝ)*((⌈C⌉₊:ℝ)+1+2*B)≤37*(1/log 2+1)*L*W := by
    have H:=mul_le_mul hceilW' hsum (by positivity) (show 0≤(1/log 2+1)*W by positivity)
    nlinarith only [H]
  have hone : (1:ℝ)≤L*W := by nlinarith [mul_nonneg (show 0≤L-1 by linarith) (show 0≤W-1 by linarith)]
  have hup := neg_family_divisor_bound (X:=X) hC (negParamJ X) (B:=B)
  have hupr : (D (↑(negFamily X C B (negParamJ X)):Set ℕ) X:ℝ)≤
      1+(B:ℝ)*((negBin C X:ℝ)+1)*(2*(B:ℝ)+1)+(⌈W/log 2⌉₊:ℝ)*((⌈C⌉₊:ℝ)+1+2*B) := by exact_mod_cast hup
  have hd : (D (↑(negFamily X C B (negParamJ X)):Set ℕ) X:ℝ)≤K*L*W:=by
    dsimp [K]
    ring_nf at hupr hpart hpart2 ⊢
    linarith
  have hwle:W≤log L:=by change W=log L/2 at hWe; linarith [log_nonneg hL1]
  exact hd.trans (mul_le_mul_of_nonneg_left hwle (by positivity))

#print axioms neg_divisor_uniform_upper
end ErdosSarkozySharp
