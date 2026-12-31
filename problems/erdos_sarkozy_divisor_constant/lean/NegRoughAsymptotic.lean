module
public import problems.erdos_sarkozy_divisor_constant.lean.NegParameterBasics
public import problems.erdos_sarkozy_divisor_constant.lean.RoughProduct
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- Uniform cofactor range. The sieve cutoff y is exponentially smaller
than N, even at the smallest allowed cofactor. -/
def NegCofactorRange (X j N:ℕ):Prop :=
  0<N ∧ N≤X ∧ log (X:ℝ)-5*negS j≤log (N:ℝ)

theorem neg_rough_uniform_lower : ∃ c:ℝ,0<c ∧ ∀ᶠ X:ℕ in atTop,
    ∀ j∈negParamJ X,∀ N:ℕ,NegCofactorRange X j N→
      2≤negParamY j ∧ negParamY j≤N ∧
      c*(N:ℝ)/log (negParamY j:ℝ)≤((roughSquarefreeSet N (negParamY j)).card:ℝ) := by
  obtain ⟨c,hc,hprod⟩:=rough_product_uniform_lower
  obtain ⟨M,hM,hmert⟩:=publishedMertens_proved.1
  refine ⟨c/2,by positivity,?_⟩
  let W:=max 1000 (max (2*(M+log 2)) (4*log (16/c)))
  filter_upwards [ell_top.eventually_ge_atTop W,eventually_ge_atTop (3:ℕ)] with X hXl hX
  intro j hj N hN
  let L:=ell X
  let T:=log (X:ℝ)
  let S:=negS j
  let y:=negParamY j
  let m:=negParamK X+1
  have hL1000:1000≤L := (le_max_left _ _).trans hXl
  have hL0:0<L:=by linarith
  have hL2:2≤L:=by linarith
  have hT:0<T:=log_pos (by exact_mod_cast (show 1<X by omega))
  have heT:exp L=T:=exp_log hT
  have hS0:0<S:=negS_pos j
  have hS1:1≤S:=by unfold S negS; exact one_le_pow₀ (by norm_num)
  have hSb:=neg_param_J_bounds hL0.le hj
  have hY:=neg_param_Y_bounds (j:=j)
  have hy2:2≤y:=hY.1
  have hy0:(0:ℝ)<y:=by exact_mod_cast (show 0<y by omega)
  have hyLog:0<log (y:ℝ):=log_pos (by exact_mod_cast (show 1<y by omega))
  have hN0:(0:ℝ)<N:=by exact_mod_cast hN.1
  have hNlog : T-5*S≤log (N:ℝ):=hN.2.2
  have hK:=neg_param_K_bounds (X:=X) hL0.le
  have hmlo:10*L≤(m:ℝ):=by simpa [m,Nat.cast_succ] using hK.2.1
  have hmhi:(m:ℝ)≤12*L:=by
    have H':(m:ℝ)≤10*L+4:=by simpa [m,Nat.cast_succ] using hK.2.2
    linarith
  have hpow : L^2/8≤exp (L/2) := by
    have H:=Real.pow_div_factorial_le_exp (L/2) (show 0≤L/2 by positivity) 2
    norm_num at H
    nlinarith only [H]
  have hbig : 72*L+10≤exp (L/2) := by
    have H : 72*L+10≤L^2/8 := by nlinarith [mul_nonneg (show 0≤L-1000 by linarith) hL0.le]
    exact H.trans hpow
  have hTsplit : (72*L+10)*S≤T := by
    have hT2 : exp (L/2)*exp (L/2)=T := by rw [←exp_add,show L/2+L/2=L by ring,heT]
    rw [←hT2]
    exact mul_le_mul hbig hSb.2 hS0.le (exp_pos _).le
  have hTlarge : 4*L≤T := by
    have H := le_mul_of_one_le_right (show 0≤72*L+10 by positivity) hS1
    linarith
  have hyN : y≤N := by
    have H : log (y:ℝ)≤log (N:ℝ) := by
      have J : 7*S≤T:=by
        have J' := mul_le_mul_of_nonneg_right (show 7≤72*L+10 by linarith) hS0.le
        exact J'.trans hTsplit
      linarith [hY.2.2]
    exact_mod_cast (log_le_log_iff hy0 hN0).mp H
  have hMbound : primeHarmonic y≤L := by
    have H := (abs_le.mp (hmert y hy2)).2
    have hlogS : log S≤L/2 := by
      exact (log_le_log hS0 hSb.2).trans_eq (log_exp _)
    have he : ell y≤log 2+L/2 := by
      unfold ell
      have J := log_le_log hyLog hY.2.2
      rw [log_mul (by norm_num) hS0.ne'] at J
      linarith
    have hL' : 2*(M+log 2)≤L := (le_max_left _ _).trans ((le_max_right _ _).trans hXl)
    linarith
  have htail := rough_tail_scalar (show 0≤primeHarmonic y by unfold primeHarmonic; positivity) hMbound hmlo
  have hlogy1 : log ((y:ℝ)+1)≤3*S := by
    have hyy : (y:ℝ)+1≤2*(y:ℝ) := by linarith [show (1:ℝ)≤y by exact_mod_cast (show 1≤y by omega)]
    have hh := log_le_log (by positivity : 0<(y:ℝ)+1) hyy
    rw [log_mul (by norm_num) hy0.ne'] at hh
    have hl2 : log (2:ℝ)≤1:=by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hY.2.2]
  have hfloor_ratio : ((y+1:ℝ)^m)/(N:ℝ)≤exp (-T/2) := by
    have hA : (m:ℝ)*log ((y:ℝ)+1)≤36*L*S := by
      have ht:=mul_le_mul hmhi hlogy1 (log_nonneg (by linarith : (1:ℝ)≤(y:ℝ)+1)) (show 0≤12*L by positivity)
      nlinarith only [ht]
    have hB : 2*(36*L*S+5*S)≤T:=by nlinarith only [hTsplit]
    have hlog : (m:ℝ)*log ((y:ℝ)+1)-log (N:ℝ)≤ -T/2:=by linarith
    have H:=exp_le_exp.mpr hlog
    rw [exp_sub,exp_nat_mul,exp_log (by positivity : 0<(y:ℝ)+1),exp_log hN0] at H
    exact H
  have hylower : exp (2*S)/2≤(y:ℝ) := by
    have H:=Nat.lt_floor_add_one (exp (2*S))
    change exp (2*S)<(y:ℝ)+1 at H
    have hE:2≤exp (2*S):=by linarith [add_one_le_exp (2*S)]
    linarith
  have hyupper : log (y:ℝ)≤2*exp (L/2):=hY.2.2.trans (mul_le_mul_of_nonneg_left hSb.2 (by norm_num))
  have htailerr : log (y:ℝ)*(exp (4*primeHarmonic y)/4^m)≤2*exp (-L/4) := by
    calc
      _ ≤ (2*exp (L/2))*exp (-6*L) := mul_le_mul hyupper htail (by positivity) (by positivity)
      _ = 2*exp (L/2-6*L) := by rw [mul_assoc, ←exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have hfloorerr : log (y:ℝ)*((y+1:ℝ)^m/(N:ℝ))≤2*exp (-L/4) := by
    calc
      _ ≤ (2*exp (L/2))*exp (-T/2) := mul_le_mul hyupper hfloor_ratio (by positivity) (by positivity)
      _ = 2*exp (L/2-T/2) := by rw [mul_assoc,←exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have hsqerr : log (y:ℝ)*(1/(y:ℝ))≤4*exp (-L/4) := by
    have hh : log (y:ℝ)/(y:ℝ)≤ (2*S)/(exp (2*S)/2) := by
      exact div_le_div_of_nonneg_right hY.2.2 hy0.le |>.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hylower)
    have hsL:S≥L/4:= (le_trans (by linarith [add_one_le_exp (L/4)]) hSb.1)
    calc
      _ = log (y:ℝ)/(y:ℝ) := by ring
      _ ≤ (2*S)/(exp (2*S)/2) := hh
      _ = 4*S*exp (-2*S) := by rw [show -2*S=-(2*S) by ring,exp_neg];ring
      _ ≤ 4*exp (-S) := by
        have H := mul_le_mul_of_nonneg_right (show S≤exp S by linarith [add_one_le_exp S]) (exp_nonneg (-2*S))
        rw [←exp_add,show S+ -2*S = -S by ring] at H
        nlinarith only [H]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have hLthreshold : 4*log (16/c)≤L := (le_max_right _ _).trans ((le_max_right _ _).trans hXl)
  have hsmall : 8*exp (-L/4)≤c/2 := by
    have H:=exp_le_exp.mpr (show -L/4≤-log (16/c) by linarith)
    rw [exp_neg,exp_log (by positivity)] at H
    have hh:(16/c)⁻¹=c/16:=by field_simp
    rw [hh] at H
    linarith
  have herr : exp (4*primeHarmonic y)/4^m+1/(y:ℝ)+((y+1:ℝ)^m)/(N:ℝ)≤c/2/log (y:ℝ) := by
    apply (le_div_iff₀ hyLog).mpr
    have H:= htailerr
    have J:= hfloorerr
    have K:= hsqerr
    nlinarith only [H,J,K,hsmall]
  have hprod' := hprod y hy2
  have hR:=rough_squarefree_lower N y (by omega : 1≤y) hK.1
  refine ⟨hy2,hyN,?_⟩
  have hmain : c/2*(N:ℝ)/log (y:ℝ)≤(N:ℝ)*(roughProduct y-exp (4*primeHarmonic y)/4^m-1/(y:ℝ))-(y+1:ℝ)^m := by
    have H:=mul_le_mul_of_nonneg_left herr hN0.le
    have J:=mul_le_mul_of_nonneg_left hprod' hN0.le
    have he : (N:ℝ)*(((y+1:ℝ)^m)/(N:ℝ))=(y+1:ℝ)^m := by field_simp
    ring_nf at H J he ⊢
    linarith
  exact hmain.trans hR

#print axioms neg_rough_uniform_lower
end ErdosSarkozySharp
