module
public import problems.erdos_0983.lean.growth.PolyParams
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem poly_wide_r_scale {β:ℝ} (hβ:0<β) (l:ℕ) :
    Tendsto (fun n=>log ((4*polyR β l n:ℕ):ℝ)/X n) atTop (𝓝 β) := by
  have hR0 : ∀ᶠ n in atTop,0<(polyR β l n:ℝ) := by
    filter_upwards [(poly_y_top hβ).eventually_gt_atTop 0] with n hn
    unfold polyR; positivity
  have H := poly_log_mul (f:=fun _=>(4:ℝ)) (g:=fun n=>(polyR β l n:ℝ))
    (Eventually.of_forall (fun _=>by norm_num)) hR0 (poly_log_const _) (poly_R_scale hβ l)
  simpa [Nat.cast_mul] using H

/-- All numeric gates shared by the low and improved high polynomial branches. -/
theorem poly_numeric_wide_eventual {t:ℕ→ℕ} {α β b:ℝ} {D0 l:ℕ}
    (ha:0<α) (ha1:α<1) (hβ:0<β) (hβα:2*β<α)
    (hb:0<b) (hba:b<α) (hbal:1-b<α) (hD:1<β*((D0+1:ℕ):ℝ))
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 α)) :
    ∀ᶠ n in atTop,
    let y := polyY β n
    let B := polyB b n
    let m := polyM t n
    let R := polyR β l n
    let r := 4*R
    let u := Nat.log 2 n
    6≤y ∧ 0<B ∧ B≤n ∧ 0<m ∧ 4*B≤m ∧ 4*(n/B+1)≤m ∧
    m*(D0+1)*(u+1)^2≤t n/16 ∧
    2*m*(u+2)^2*(u+1)^2≤t n/4 ∧
    2*(B+1)*r^2<m^2 ∧
    y+(r/2+1)≤r ∧ r/2+1+2*u≤r ∧ r<t n/4 ∧ r≤n.primeCounting ∧
    n<(y+1)^(D0+1) ∧ 8*u≤y/2 ∧ 4*D0≤y/2 ∧ 4*l+2≤y := by
  let y := polyY β
  let B := polyB b
  let m := polyM t
  let R := polyR β l
  let r := fun n=>4*R n
  let u := fun n=>Nat.log 2 n
  obtain ⟨hy,hYL⟩ := poly_power_floor_scale hβ
  obtain ⟨hB,hBL⟩ := poly_power_floor_scale hb
  obtain ⟨hm,hML⟩ := poly_m_scale ha ht
  have hRL := poly_wide_r_scale hβ l
  change (∀ᶠ n in atTop,2≤y n) at hy
  change Tendsto (fun n=>log (y n:ℝ)/X n) atTop (𝓝 β) at hYL
  change (∀ᶠ n in atTop,2≤B n) at hB
  change Tendsto (fun n=>log (B n:ℝ)/X n) atTop (𝓝 b) at hBL
  change (∀ᶠ n in atTop,2≤m n) at hm
  change Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 α) at hML
  change Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 β) at hRL
  have hy0 : ∀ᶠ n in atTop,0<(y n:ℝ) := by filter_upwards [hy] with n hn; exact_mod_cast (show 0<y n by omega)
  have hy1 : ∀ᶠ n in atTop,1≤(y n:ℝ) := by filter_upwards [hy] with n hn; exact_mod_cast (show 1≤y n by omega)
  have hB0 : ∀ᶠ n in atTop,0<(B n:ℝ) := by filter_upwards [hB] with n hn; exact_mod_cast (show 0<B n by omega)
  have hB1 : ∀ᶠ n in atTop,1≤(B n:ℝ) := by filter_upwards [hB] with n hn; exact_mod_cast (show 1≤B n by omega)
  have hm0 : ∀ᶠ n in atTop,0<(m n:ℝ) := by filter_upwards [hm] with n hn; exact_mod_cast (show 0<m n by omega)
  have hr0 : ∀ᶠ n in atTop,0<(r n:ℝ) := by
    filter_upwards [hy] with n hn
    have hp : 0<y n := by omega
    exact_mod_cast (show 0<r n by dsimp [r,R,polyR,y] at *; positivity)
  have hlabel : ∀ᶠ n in atTop,4*B n≤m n := by
    have H := poly_log_mul (f:=fun _=>(4:ℝ)) (g:=fun n=>(B n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hB0 (poly_log_const _) hBL
    have J := poly_log_lt (show 0+b<α by linarith) (hB0.mono (fun _ h=>by positivity)) hm0 H hML
    filter_upwards [J] with n hn
    exact_mod_cast hn.le
  have hBplus := poly_log_add_one hB1 hBL
  have hone : ∀ᶠ n in atTop,2*(B n+1)*(r n)^2<(m n)^2 := by
    have h1 := poly_log_mul (f:=fun _=>(2:ℝ)) (g:=fun n=>(B n:ℝ)+1) (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity)) (poly_log_const _) hBplus
    have h2 := poly_log_pow 2 hRL
    have h3 := poly_log_mul (f:=fun n=>2*((B n:ℝ)+1)) (g:=fun n=>(r n:ℝ)^2) (Eventually.of_forall (fun _=>by positivity)) (hr0.mono (fun _ h=>by positivity)) h1 h2
    have h4 := poly_log_pow 2 hML
    have J := poly_log_lt (show 0+b+(2:ℕ)*β<(2:ℕ)*α by norm_num; linarith) (hr0.mono (fun _ h=>by positivity)) (hm0.mono (fun _ h=>by positivity)) h3 h4
    filter_upwards [J] with n hn
    exact_mod_cast hn
  have hsmooth : ∀ᶠ n in atTop,r n<t n/4 := by
    have H := poly_log_mul (f:=fun _=>(8:ℝ)) (g:=fun n=>(r n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hr0 (poly_log_const _) hRL
    have J := poly_log_lt (show 0+β<α by linarith) (hr0.mono (fun _ h=>by positivity)) (ht0.mono (fun _ h=>by exact_mod_cast h)) H ht
    filter_upwards [J,hr0] with n hn hr
    have H' : 8*r n<t n := by exact_mod_cast hn
    have hrn : 0<r n := by exact_mod_cast hr
    omega
  have hpπ : ∀ᶠ n:ℕ in atTop,0<(n.primeCounting:ℝ) := by
    filter_upwards [Param.pnt_tenth_bounds,X_tendsto.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hn hx hn0
    change (9/10:ℝ)*n≤(n.primeCounting:ℝ)*X n ∧ _ at hn
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg h hx.le
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
    linarith only [H,hn.1,hnR]
  have hrn : ∀ᶠ n in atTop,r n≤n.primeCounting := by
    filter_upwards [poly_log_lt (show β<1 by linarith) hr0 hpπ hRL poly_prime_scale] with n hn
    exact_mod_cast hn.le
  have hyplus := poly_log_add_one hy1 hYL
  have hrough : ∀ᶠ n in atTop,n<(y n+1)^(D0+1) := by
    have H := poly_log_pow (D0+1) hyplus
    have J := poly_log_lt (show (1:ℝ)<((D0+1:ℕ):ℝ)*β by linarith) (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn; exact_mod_cast hn) (Eventually.of_forall (fun _=>by positivity)) poly_log_n H
    filter_upwards [J] with n hn
    exact_mod_cast hn
  have hu : ∀ᶠ n in atTop,16*(u n+2)≤y n := by
    have H := poly_log_mul (f:=fun _=>(16:ℝ)) (g:=fun n=>((u n+2:ℕ):ℝ)) (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity)) (poly_log_const _) poly_log_index
    have J := poly_log_lt (show 0+0<β by linarith) (Eventually.of_forall (fun _=>by positivity)) hy0 H hYL
    filter_upwards [J] with n hn
    exact_mod_cast hn.le
  have hlabelHigh : ∀ᶠ n in atTop,4*(n/B n+1)≤m n := by
    have hdiv0 : ∀ᶠ n:ℕ in atTop,0<(n:ℝ)/(B n:ℝ) := by
      filter_upwards [hB0,eventually_gt_atTop (0:ℕ)] with n hb hn
      exact div_pos (by exact_mod_cast hn) hb
    have hdivL : Tendsto (fun n:ℕ=>log ((n:ℝ)/(B n:ℝ))/X n) atTop (𝓝 (1-b)) := by
      apply (poly_log_n.sub hBL).congr'
      filter_upwards [hB0,eventually_gt_atTop (0:ℕ)] with n hb hn
      rw [Real.log_div (by exact_mod_cast hn.ne') hb.ne',sub_div]
    have hdiv1 : ∀ᶠ n:ℕ in atTop,1≤(n:ℝ)/(B n:ℝ) := by
      filter_upwards [hB0,eventually_gt_atTop (0:ℕ),X_tendsto.eventually_gt_atTop 0] with n hb0 hn hx
      have H : (B n:ℝ)≤exp (b*X n) := Nat.floor_le (by positivity)
      have J : exp (b*X n)≤(n:ℝ) := by
        rw [←Real.exp_log (show 0<(n:ℝ) by exact_mod_cast hn)]
        apply Real.exp_le_exp.mpr
        change b*X n≤X n
        nlinarith only [mul_nonneg (show 0≤1-b by linarith) hx.le]
      exact (le_div_iff₀ hb0).mpr (by simpa using H.trans J)
    have H := poly_log_mul (f:=fun _=>(4:ℝ)) (g:=fun n=>(n:ℝ)/(B n:ℝ)+1)
      (Eventually.of_forall (fun _=>by norm_num)) (hdiv0.mono (fun _ h=>by linarith)) (poly_log_const _) (poly_log_add_one hdiv1 hdivL)
    have J := poly_log_lt (show 0+(1-b)<α by linarith) (hdiv0.mono (fun _ h=>by positivity)) hm0 H hML
    filter_upwards [J] with n hn
    have H' : (4*(n/B n+1:ℕ):ℝ)≤4*((n:ℝ)/(B n:ℝ)+1) := by push_cast; gcongr; exact Nat.cast_div_le
    exact_mod_cast (H'.trans hn.le)
  filter_upwards [hy,hB,hm,hlabel,hlabelHigh,hone,hsmooth,hrn,hrough,hu,ht0,
    X_tendsto.eventually_gt_atTop 0,L_tendsto.eventually_ge_atTop (max (log (16*(D0+1:ℕ))) 16),upper_J_bound,
    (poly_y_top hβ).eventually_ge_atTop (max 6 (max (8*D0) (4*l+2))),eventually_gt_atTop (0:ℕ)] with n hy' hB' hm' hlabel' hlabelHigh' hone' hsmooth' hrn' hrough' hu' ht' hx hl hJ hybig hn0
  have hy'':6≤y n := (le_max_left _ _).trans hybig
  have hBpos:0<B n := by omega
  have hBn : B n≤n := by
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
    have H : (B n:ℝ)≤exp (b*X n) := Nat.floor_le (by positivity)
    have J : exp (b*X n)≤(n:ℝ) := by
      rw [←Real.exp_log hnR]
      apply Real.exp_le_exp.mpr
      change b*X n≤X n
      nlinarith only [mul_nonneg (show 0≤1-b by linarith) hx.le]
    exact_mod_cast H.trans J
  have hmp : (0:ℝ)<m n := by exact_mod_cast (show 0<m n by omega)
  have htR : (0:ℝ)<t n := by exact_mod_cast ht'
  have hmlog : log (m n:ℝ)≤log (t n:ℝ)-10*L n := by
    have H : (m n:ℝ)≤exp (log (t n:ℝ)-10*L n) := Nat.floor_le (by positivity)
    simpa using Real.log_le_log hmp H
  have hJlog : log ((u n+1:ℕ):ℝ)≤2*L n := by
    have H := Real.log_le_log (show 0<((u n+1:ℕ):ℝ) by positivity) hJ
    simpa using H
  have hJpos : (0:ℝ)<((u n+1:ℕ):ℝ) := by positivity
  have hJ2pos : (0:ℝ)<((u n+2:ℕ):ℝ) := by positivity
  have hJ2log : log ((u n+2:ℕ):ℝ)≤log 2+2*L n := by
    have H : ((u n+2:ℕ):ℝ)≤2*((u n+1:ℕ):ℝ) := by push_cast; linarith
    have J := Real.log_le_log hJ2pos H
    rw [Real.log_mul (by norm_num) hJpos.ne'] at J
    linarith
  have hDpos : 0<((D0+1:ℕ):ℝ) := by positivity
  have hlowCount : m n*(D0+1)*(u n+1)^2≤t n/16 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<16)).mpr
    have H : (m n:ℝ)*((D0+1:ℕ):ℝ)*((u n+1:ℕ):ℝ)^2*16≤t n := by
      apply (Real.log_le_log_iff (by positivity) htR).mp
      rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),
        Real.log_mul hmp.ne' hDpos.ne',Real.log_pow]
      have H := (le_max_left _ _).trans hl
      rw [Real.log_mul (by norm_num) hDpos.ne'] at H
      have hL16 : 16≤L n := (le_max_right _ _).trans hl
      norm_num only [Nat.cast_ofNat]
      linarith only [hmlog,hJlog,H,hL16]
    exact_mod_cast H
  have hhighCount : 2*m n*(u n+2)^2*(u n+1)^2≤t n/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have H : 2*(m n:ℝ)*((u n+2:ℕ):ℝ)^2*((u n+1:ℕ):ℝ)^2*4≤t n := by
      apply (Real.log_le_log_iff (by positivity) htR).mp
      rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hmp.ne',Real.log_pow,Real.log_pow]
      have hL16 : 16≤L n := (le_max_right _ _).trans hl
      norm_num only [Nat.cast_ofNat]
      linarith only [hmlog,hJlog,hJ2log,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num),hL16]
    exact_mod_cast H
  have hrdef : r n=4*(8*(4*l+2)*y n) := rfl
  have hrhalf : r n/2=16*(4*l+2)*y n := by
    calc
      _ = 2*(8*(4*l+2)*y n) := by rw [hrdef]; omega
      _ = _ := by ring
  have hRlarge : 16*y n≤16*(4*l+2)*y n := Nat.mul_le_mul_right (y n) (show 16≤16*(4*l+2) by omega)
  have hReven : r n=2*(r n/2) := by dsimp [r]; omega
  change max 6 (max (8*D0) (4*l+2))≤y n at hybig
  have hybig' : max (8*D0) (4*l+2)≤y n := (le_max_right _ _).trans hybig
  change 6≤y n ∧ 0<B n ∧ B n≤n ∧ 0<m n ∧ 4*B n≤m n ∧ 4*(n/B n+1)≤m n ∧
    m n*(D0+1)*(u n+1)^2≤t n/16 ∧
    2*m n*(u n+2)^2*(u n+1)^2≤t n/4 ∧
    2*(B n+1)*(r n)^2<(m n)^2 ∧
    y n+(r n/2+1)≤r n ∧ r n/2+1+2*u n≤r n ∧ r n<t n/4 ∧ r n≤n.primeCounting ∧
    n<(y n+1)^(D0+1) ∧ 8*u n≤y n/2 ∧ 4*D0≤y n/2 ∧ 4*l+2≤y n
  have hyD : 8*D0≤y n := (le_max_left _ _).trans hybig'
  exact ⟨hy'',hBpos,hBn,by omega,hlabel',hlabelHigh',hlowCount,hhighCount,hone',by omega,by omega,hsmooth',hrn',hrough',by omega,by omega,(le_max_right _ _).trans hybig'⟩


#print axioms poly_numeric_wide_eventual
end Erdos983Intermediate.Growth
