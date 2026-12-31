module
public import problems.erdos_0983.lean.growth.PolyParams
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem poly_K_two {β:ℝ} (hβ:0<β) :
    ∀ᶠ n in atTop,2≤sampleK n (polyY β n) := by
  obtain ⟨hb,hk⟩ := poly_K_scale hβ
  have hp : ∀ᶠ n in atTop,0<sampleK n (polyY β n) := hb.mono (fun _ h=>zero_lt_one.trans_le h.1)
  have H := poly_log_lt hβ (Eventually.of_forall (fun _=>show (0:ℝ)<2 from by norm_num)) hp (poly_log_const 2) hk
  exact H.mono (fun _ h=>h.le)

/-- A fixed graph radius works uniformly in all polynomial dyadic classes. -/
theorem poly_graph_numeric_eventual {t:ℕ→ℕ} {α β η:ℝ} {l:ℕ}
    (ha:0<α) (hβ:0<β) (hβα:β<α) (hη:0<η) (hηa:η<α)
    (hl:1<η*(l:ℝ))
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 α)) :
    ∀ᶠ n in atTop,
    let y := polyY β n
    let m := polyM t n
    let R := polyR β l n
    let D := polyGraphD η n
    1≤D ∧ R+(4*l+2)≤2*D*y ∧ 2*(2*D+R+(4*l+2))<m ∧
      4*n+2<(D/2)^l := by
  let y := polyY β
  let m := polyM t
  let R := polyR β l
  let D := polyGraphD η
  have hDtop : Tendsto D atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (X_tendsto.const_mul_atTop hη))
  obtain ⟨hD,hDL⟩ := poly_power_floor_scale hη
  change (∀ᶠ n in atTop,2≤D n) at hD
  change Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η) at hDL
  obtain ⟨hm,hML⟩ := poly_m_scale ha ht
  change (∀ᶠ n in atTop,2≤m n) at hm
  change Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 α) at hML
  have hRL := poly_R_scale hβ l
  change Tendsto (fun n=>log (R n:ℝ)/X n) atTop (𝓝 β) at hRL
  have hD0 : ∀ᶠ n in atTop,0<(D n:ℝ) := hD.mono (fun n h=>by exact_mod_cast (show 0<D n by omega))
  have hm0 : ∀ᶠ n in atTop,0<(m n:ℝ) := hm.mono (fun n h=>by exact_mod_cast (show 0<m n by omega))
  have hR0 : ∀ᶠ n in atTop,0<(R n:ℝ) := by
    filter_upwards [(poly_y_top hβ).eventually_gt_atTop 0] with n hn
    unfold R polyR; positivity
  have hd16 : ∀ᶠ n in atTop,16*D n<m n := by
    have H := poly_log_mul (f:=fun _=>(16:ℝ)) (g:=fun n=>(D n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hD0 (poly_log_const _) hDL
    have J := poly_log_lt (show 0+η<α by linarith) (hD0.mono (fun _ h=>by positivity)) hm0 H hML
    filter_upwards [J] with n hn; exact_mod_cast hn
  have hR8 : ∀ᶠ n in atTop,8*R n<m n := by
    have H := poly_log_mul (f:=fun _=>(8:ℝ)) (g:=fun n=>(R n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hR0 (poly_log_const _) hRL
    have J := poly_log_lt (show 0+β<α by linarith) (hR0.mono (fun _ h=>by positivity)) hm0 H hML
    filter_upwards [J] with n hn; exact_mod_cast hn
  have hm8 : ∀ᶠ n in atTop,8*(4*l+2)<m n := by
    have J := poly_log_lt ha (f:=fun _=>((8*(4*l+2):ℕ):ℝ)) (Eventually.of_forall (fun _=>by positivity)) hm0 (poly_log_const _) hML
    filter_upwards [J] with n hn; exact_mod_cast hn
  have hDfloor := Phase.floor_exp_lower (fun n=>η*X n) (X_tendsto.const_mul_atTop hη)
  have hXl := (X_tendsto.const_mul_atTop (show 0<η*(l:ℝ)-1 by linarith)).eventually_gt_atTop ((l+1:ℝ)*log 6)
  filter_upwards [hD,hDtop.eventually_ge_atTop (5*(4*l+2)),hd16,hR8,hm8,
    (poly_y_top hβ).eventually_ge_atTop 1,hDfloor,hXl,eventually_gt_atTop (0:ℕ)] with n hd hdM hd16 hR8 hm8 hy hf hx hn
  change 1≤D n ∧ R n+(4*l+2)≤2*D n*y n ∧ 2*(2*D n+R n+(4*l+2))<m n ∧ 4*n+2<(D n/2)^l
  refine ⟨by omega,?_,by omega,?_⟩
  · change 1≤y n at hy
    have H : 8*(4*l+2)*y n+(4*l+2)≤9*(4*l+2)*y n := by nlinarith only [Nat.mul_le_mul_left (4*l+2) hy]
    have J := Nat.mul_le_mul_right (y n) (show 9*(4*l+2)≤2*D n by omega)
    exact H.trans J
  · have hf' : exp (η*X n)/2≤(D n:ℝ) := hf
    have hd2 : D n≤3*(D n/2) := by omega
    have hd2R : (D n:ℝ)≤3*((D n/2:ℕ):ℝ) := by exact_mod_cast hd2
    have hdiv : exp (η*X n)/6≤((D n/2:ℕ):ℝ) := by linarith only [hf',hd2R]
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    have H : (6:ℝ)*n<(exp (η*X n)/6)^l := by
      calc
        _ = exp (log 6+X n) := by unfold X; rw [Real.exp_add,Real.exp_log (by norm_num),Real.exp_log hnR]
        _ < exp ((l:ℝ)*(η*X n-log 6)) := by
          apply Real.exp_lt_exp.mpr
          change (η*(l:ℝ)-1)*X n>((l+1:ℝ)*log 6) at hx
          nlinarith only [hx]
        _ = _ := by rw [Real.exp_nat_mul,Real.exp_sub,Real.exp_log (by norm_num)]
    have J := H.trans_le (pow_le_pow_left₀ (by positivity) hdiv l)
    have H' : (4*n+2:ℕ)≤6*n := by omega
    exact H'.trans_lt (by exact_mod_cast J)

#print axioms poly_K_two
#print axioms poly_graph_numeric_eventual
end Erdos983Intermediate.Growth
