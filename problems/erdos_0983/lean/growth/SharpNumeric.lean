module
public import problems.erdos_0983.lean.growth.AsymptoticUpper
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def sharpT (S : ℕ→ℝ) (n : ℕ) : ℕ := ⌊exp (3*S n)⌋₊
noncomputable def sharpM (S : ℕ→ℝ) (n : ℕ) : ℕ := ⌊exp (X n-S n-5*L n)⌋₊
noncomputable def sharpD (δ : ℝ) (S : ℕ→ℝ) (n : ℕ) : ℕ := ⌊exp (δ*S n)⌋₊

theorem sharp_numeric_eventual {S : ℕ→ℝ} {t y : ℕ→ℕ} {D0 : ℕ}
    (hD0 : 0<D0)
    (hS : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hY : Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, 2≤y n)
    (ht : ∀ᶠ n in atTop,(t n:ℝ)=exp (X n-S n)) :
    ∀ᶠ n in atTop,
    let B := upperB n
    let T := sharpT S n
    let m := sharpM S n
    let r := D0*y n
    0<B ∧ B≤n ∧ 0<T ∧ T≤B ∧ 0<m ∧ 4*B≤m ∧
    (r/2+1)*(n/B)^2≤t n/4 ∧ m*(Nat.log 2 n+1)^2≤t n/16 ∧
    r<t n/4 ∧ r≤n.primeCounting ∧ 2*(T+1)*r^2<m^2 ∧
    X n-S n-5*L n-log 2≤log (m:ℝ) ∧ log (r:ℝ)≤log (D0:ℝ)+log (y n:ℝ) := by
  let r := fun n=>D0*y n
  have hrlog : ∀ᶠ n in atTop, log (r n:ℝ)=log (D0:ℝ)+log (y n:ℝ) := by
    filter_upwards [hy] with n hn
    dsimp [r]
    push_cast
    rw [Real.log_mul (by exact_mod_cast hD0.ne') (by exact_mod_cast (show y n ≠ 0 by omega))]
  have hrS : Tendsto (fun n=>log (r n:ℝ)/S n) atTop (𝓝 0) := by
    have H := (hS.inv_tendsto_atTop.const_mul (log (D0:ℝ))).add hY
    simp only [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [hrlog] with n hn
    simp only [Pi.inv_apply]
    rw [hn,add_div]
    simp [div_eq_mul_inv]
  have hrX : Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 0) := by
    have H := hrS.mul hSX
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hx
    field_simp
  have hrge : ∀ᶠ n in atTop,2≤r n := by
    filter_upwards [hy] with n hn
    dsimp [r]
    calc
      2≤y n := hn
      _=1*y n := by simp
      _≤D0*y n := Nat.mul_le_mul_right _ (by omega)
  have hprev := upper_params_eventual hS hSX hrS hrge ht
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hMt : Tendsto (fun n=>X n-S n-5*L n) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (X_tendsto.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    filter_upwards [X_tendsto.eventually_gt_atTop 0,hSX.eventually_lt_const (by norm_num : (0:ℝ)<1/100),
      hLX.eventually_lt_const (by norm_num : (0:ℝ)<1/100)] with n hx hs hl
    have HS := (div_lt_iff₀ hx).mp hs
    have HL := (div_lt_iff₀ hx).mp hl
    linarith
  have hBfloor := Phase.floor_exp_lower (fun n=>3/5*X n)
    (X_tendsto.const_mul_atTop (by norm_num : (0:ℝ)<3/5))
  have hMfloor := Phase.floor_exp_lower _ hMt
  have hTfloor := Phase.floor_exp_lower (fun n=>3*S n) (hS.const_mul_atTop (by norm_num : (0:ℝ)<3))
  filter_upwards [hprev,hBfloor,hMfloor,hTfloor,ht,hrlog,hrge,upper_J_bound,
    X_tendsto.eventually_ge_atTop 1000,L_tendsto.eventually_ge_atTop 16,hS.eventually_gt_atTop 0,
    hSX.eventually_le_const (by norm_num : (0:ℝ)<1/100),
    hLX.eventually_le_const (by norm_num : (0:ℝ)<1/100),
    hrX.eventually_le_const (by norm_num : (0:ℝ)<1/100)] with n hp hbf hmf htf hte hrl hrg hJ hX hL hS0 hs hl hyr
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (r n/2+1)*(n/upperB n)^2≤t n/4 ∧ _ ∧ r n<t n/4 ∧ r n≤n.primeCounting ∧ 2*(sharpT S n+1)*(r n)^2<(sharpM S n)^2 ∧ _ ∧ log (r n:ℝ)≤_
  obtain ⟨hb,hbn,_,hh,_,_,hrt,hrp,_⟩ := hp
  have hx : 0<X n := by linarith
  have hsr := (div_le_iff₀ hx).mp hs
  have hlr := (div_le_iff₀ hx).mp hl
  have hry := (div_le_iff₀ hx).mp hyr
  have hRpos : (0:ℝ)<r n := by exact_mod_cast (show 0<r n by omega)
  have hRup : (r n:ℝ)≤exp (X n/100) := by
    rw [←Real.exp_log hRpos]
    exact exp_le_exp.mpr (by linarith)
  have hBlo : exp (11/20*X n)≤(upperB n:ℝ) := by
    apply le_trans _ hbf
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hBup : (upperB n:ℝ)≤exp (3/5*X n) := Nat.floor_le (by positivity)
  have hMup : (sharpM S n:ℝ)≤exp (X n-S n-5*L n) := Nat.floor_le (by positivity)
  have hMlo : exp (9/10*X n)≤(sharpM S n:ℝ) := by
    apply le_trans _ hmf
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hTup : (sharpT S n:ℝ)≤exp (3*S n) := Nat.floor_le (by positivity)
  have hTlo : 0<(sharpT S n:ℝ) := (by positivity : 0<exp (3*S n)/2).trans_le htf
  have hmpos : 0<sharpM S n := by exact_mod_cast (exp_pos _).trans_le hMlo
  have hTpos : 0<sharpT S n := by exact_mod_cast hTlo
  have hTb : sharpT S n≤upperB n := by
    exact_mod_cast hTup.trans ((exp_le_exp.mpr (show 3*S n≤11/20*X n by linarith)).trans hBlo)
  have hmB : 4*upperB n≤sharpM S n := by
    have H : 4*(upperB n:ℝ)≤sharpM S n := by
      calc
        _ ≤ 4*exp (3/5*X n) := by gcongr
        _ = exp (log 4+3/5*X n) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
        _ ≤ exp (9/10*X n) := Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
        _ ≤ _ := hMlo
    exact_mod_cast H
  have hhigh : (r n/2+1)*(n/upperB n)^2≤t n/4 := by
    apply le_trans _ hh
    exact Nat.mul_le_mul_right _ (by omega)
  have hbands : sharpM S n*(Nat.log 2 n+1)^2≤t n/16 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<16)).mpr
    have H : (sharpM S n:ℝ)*((Nat.log 2 n+1:ℕ):ℝ)^2*16≤t n := by
      calc
        _ ≤ exp (X n-S n-5*L n)*exp (2*L n)^2*16 := by gcongr
        _ = exp (X n-S n-L n+log 16) := by
          rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<16),←Real.exp_add]
          congr 1
          norm_num
          ring
        _ ≤ exp (X n-S n) := Real.exp_le_exp.mpr (by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)])
        _ = _ := hte.symm
    exact_mod_cast H
  have hsmall : 2*(sharpT S n+1)*(r n)^2<(sharpM S n)^2 := by
    have he : 1≤exp (3*S n) := Real.one_le_exp (by positivity)
    have H : 2*((sharpT S n:ℝ)+1)*(r n:ℝ)^2<(sharpM S n:ℝ)^2 := by
      calc
        _ ≤ 2*(2*exp (3*S n))*exp (X n/100)^2 := by gcongr; linarith
        _ = exp (log 4+3*S n+2*(X n/100)) := by
          rw [←Real.exp_nat_mul,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
          norm_num
          ring
        _ < exp (9/10*X n)^2 := by
          rw [←Real.exp_nat_mul]
          apply Real.exp_lt_exp.mpr
          norm_num
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
        _ ≤ _ := by gcongr
    exact_mod_cast H
  have hMlog : X n-S n-5*L n-log 2≤log (sharpM S n:ℝ) := by
    have H := Real.log_le_log (by positivity : 0<exp (X n-S n-5*L n)/2) hmf
    rw [Real.log_div (by positivity) (by norm_num),Real.log_exp] at H
    exact H
  exact ⟨hb,hbn,hTpos,hTb,hmpos,hmB,hhigh,hbands,by omega,by omega,hsmall,hMlog,hrl.le⟩

theorem sharp_graph_numeric_eventual {S : ℕ→ℝ} {y : ℕ→ℕ} {D0 M l : ℕ} {δ : ℝ}
    (hδ : 0<δ) (hld : 8<δ*(l:ℝ)) (hD0 : 0<D0)
    (hS : Tendsto S atTop atTop)
    (hY : Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, 2≤y n) :
    ∀ᶠ n in atTop,
    let T := sharpT S n
    let D := sharpD δ S n
    let r := D0*y n
    2*(r+M)≤D ∧ 4*T<(D/2)^l ∧
    log (D:ℝ)≤δ*S n ∧
    ∀ P:ℕ, T<2*P → 3*S n-log 2≤log (P:ℝ) := by
  let r := fun n=>D0*y n
  have hrlog : ∀ᶠ n in atTop, log (r n:ℝ)=log (D0:ℝ)+log (y n:ℝ) := by
    filter_upwards [hy] with n hn
    dsimp [r]
    push_cast
    rw [Real.log_mul (by exact_mod_cast hD0.ne') (by exact_mod_cast (show y n ≠ 0 by omega))]
  have hrS : Tendsto (fun n=>log (r n:ℝ)/S n) atTop (𝓝 0) := by
    have H := (hS.inv_tendsto_atTop.const_mul (log (D0:ℝ))).add hY
    simp only [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [hrlog] with n hn
    simp only [Pi.inv_apply]
    rw [hn,add_div]
    simp [div_eq_mul_inv]
  have hdf := Phase.floor_exp_lower _ (hS.const_mul_atTop hδ)
  filter_upwards [hdf,hS.eventually_ge_atTop ((100+4*(M:ℝ))/δ),hS.eventually_ge_atTop 10,
    hrS.eventually_le_const (show 0<δ/4 by positivity),hy] with n hd hs hs10 hR hy'
  dsimp only
  have hs0 : 0<S n := by linarith
  have hsδ : 100+4*(M:ℝ)≤δ*S n := by
    have J := (div_le_iff₀ hδ).mp hs
    linarith
  have hDlo : exp (δ*S n)/2≤(sharpD δ S n:ℝ) := hd
  have hDup : (sharpD δ S n:ℝ)≤exp (δ*S n) := Nat.floor_le (by positivity)
  have hDpos : 0<(sharpD δ S n:ℝ) := (by positivity : 0<exp (δ*S n)/2).trans_le hDlo
  have hrpos : 0<(r n:ℝ) := by dsimp [r]; exact_mod_cast (Nat.mul_pos hD0 (by omega : 0<y n))
  have hrle : (r n:ℝ)≤exp (δ*S n/4) := by
    rw [←Real.exp_log hrpos]
    apply Real.exp_le_exp.mpr
    have J := (div_le_iff₀ hs0).mp hR
    linarith
  have hTup : (sharpT S n:ℝ)≤exp (3*S n) := Nat.floor_le (by positivity)
  have he2 : 1+δ*S n/2≤exp (δ*S n/2) := by linarith [Real.add_one_le_exp (δ*S n/2)]
  have he4 : 1+δ*S n/4≤exp (δ*S n/4) := by linarith [Real.add_one_le_exp (δ*S n/4)]
  have heq : exp (δ*S n/2)^2=exp (δ*S n) := by
    rw [←Real.exp_nat_mul]
    norm_num
    ring
  have heq' : exp (δ*S n/4)^2=exp (δ*S n/2) := by
    rw [←Real.exp_nat_mul]
    norm_num
    ring
  have hhalf : exp (δ*S n/2)≤((sharpD δ S n/2:ℕ):ℝ) := by
    have H : (sharpD δ S n:ℝ)/2-1≤((sharpD δ S n/2:ℕ):ℝ) := by
      have J : sharpD δ S n<2*(sharpD δ S n/2+1) := by omega
      have J' : (sharpD δ S n:ℝ)<2*((sharpD δ S n/2:ℕ):ℝ)+2 := by exact_mod_cast J
      linarith
    have J : exp (δ*S n/2)≤exp (δ*S n)/4-1 := by
      rw [←heq]
      have hE : 10≤exp (δ*S n/2) := by linarith
      nlinarith [sq_nonneg (exp (δ*S n/2)-10)]
    linarith
  have hdlarge : 2*(r n+M)≤sharpD δ S n := by
    have H : 2*((r n:ℝ)+M)≤(sharpD δ S n:ℝ) := by
      have H' : exp (δ*S n/2)≤(sharpD δ S n:ℝ) := hhalf.trans (by
        exact_mod_cast (Nat.div_le_self (sharpD δ S n) 2))
      have hE : (M:ℝ)+10≤exp (δ*S n/4) := by linarith
      rw [←heq'] at H'
      nlinarith [sq_nonneg (exp (δ*S n/4)-10)]
    exact_mod_cast H
  have hpowers : 4*sharpT S n<(sharpD δ S n/2)^l := by
    have H : 4*(sharpT S n:ℝ)<((sharpD δ S n/2:ℕ):ℝ)^l := by
      calc
        _ ≤ 4*exp (3*S n) := by gcongr
        _ = exp (log 4+3*S n) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
        _ < exp (δ*S n/2)^l := by
          rw [←Real.exp_nat_mul]
          apply Real.exp_lt_exp.mpr
          have J := mul_lt_mul_of_pos_right hld hs0
          nlinarith only [J,hs10,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
        _ ≤ _ := by gcongr
    exact_mod_cast H
  have hDlog : log (sharpD δ S n:ℝ)≤δ*S n := by
    rw [←Real.log_exp (δ*S n)]
    exact Real.log_le_log hDpos hDup
  refine ⟨hdlarge,hpowers,hDlog,?_⟩
  intro P hP
  have hPpos : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have H := Nat.lt_floor_add_one (exp (3*S n))
  have J : (sharpT S n:ℝ)+1≤2*(P:ℝ) := by exact_mod_cast (show sharpT S n+1≤2*P by omega)
  have K : exp (3*S n)<2*(P:ℝ) := H.trans_le J
  have Z := Real.log_lt_log (exp_pos _) K
  rw [Real.log_exp,Real.log_mul (by norm_num : (2:ℝ)≠0) hPpos.ne'] at Z
  linarith

theorem sharp_graph_numeric_eventual_triple {S : ℕ→ℝ} {y : ℕ→ℕ} {D0 M l : ℕ} {δ : ℝ}
    (hδ : 0<δ) (hld : 8<δ*(l:ℝ)) (hD0 : 0<D0)
    (hS : Tendsto S atTop atTop)
    (hY : Tendsto (fun n=>log (y n:ℝ)/S n) atTop (𝓝 0))
    (hy : ∀ᶠ n in atTop, 2≤y n) :
    ∀ᶠ n in atTop,
    let T := sharpT S n
    let d := sharpD δ S n
    let D := 3*d
    let r := D0*y n
    2*d+r+M≤D ∧ 4*T<(d/2)^l ∧
    log (D:ℝ)≤2*δ*S n ∧
    (∀ P:ℕ, T<2*P → 3*S n-log 2≤log (P:ℝ)) := by
  filter_upwards [sharp_graph_numeric_eventual (D0:=D0) (M:=M) hδ hld hD0 hS hY hy,
    hS.eventually_ge_atTop (log 3/δ),hy] with n hn hs hy'
  dsimp only at hn ⊢
  obtain ⟨hb,hp,hlog,hP⟩ := hn
  have hrpos : 0<D0*y n := Nat.mul_pos hD0 (by omega)
  have hdpos : 0<sharpD δ S n := by omega
  have hdR : (0:ℝ)<sharpD δ S n := by exact_mod_cast hdpos
  have H := (div_le_iff₀ hδ).mp hs
  refine ⟨by omega,hp,?_,hP⟩
  push_cast
  rw [Real.log_mul (by norm_num) hdR.ne']
  linarith

#print axioms sharp_numeric_eventual
#print axioms sharp_graph_numeric_eventual
#print axioms sharp_graph_numeric_eventual_triple
end Erdos983Intermediate.Growth
