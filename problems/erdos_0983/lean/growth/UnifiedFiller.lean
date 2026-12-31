module
public import problems.erdos_0983.lean.growth.GrowthScalar
public import problems.erdos_0983.lean.phase.Combined
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def fillerT (Z : ℕ→ℝ) (n:ℕ) : ℕ := ⌊exp (X n-Z n)⌋₊
noncomputable def fillerK (Z : ℕ→ℝ) (n:ℕ) : ℕ := n.primeCounting+fillerT Z n

theorem filler_raw_top {Z : ℕ→ℝ} (hZX:Tendsto (fun n=>Z n/X n) atTop (𝓝 0)) :
    Tendsto (fun n=>exp (X n-Z n)) atTop atTop := by
  have H := Real.tendsto_exp_atTop.comp (X_tendsto.const_mul_atTop (show 0<(1:ℝ)/2 by norm_num))
  refine tendsto_atTop_mono' atTop ?_ H
  filter_upwards [hZX.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),X_tendsto.eventually_gt_atTop 0] with n hz hx
  change exp ((1/2:ℝ)*X n)≤_
  exact Real.exp_le_exp.mpr (by linarith [(div_lt_iff₀ hx).mp hz])

theorem filler_properties {Z : ℕ→ℝ} (hZ:Tendsto Z atTop atTop)
    (hZX:Tendsto (fun n=>Z n/X n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,n.primeCounting<fillerK Z n ∧ fillerK Z n≤n) ∧
    Tendsto (fun n=>Phase.S (fillerK Z) n/Z n) atTop (𝓝 1) := by
  have hraw := filler_raw_top hZX
  have hTtop := tendsto_nat_floor_atTop.comp hraw
  have hT1 : ∀ᶠ n in atTop,1≤fillerT Z n := hTtop.eventually_ge_atTop 1
  have hratio : Tendsto (fun n=>(fillerT Z n:ℝ)/exp (X n-Z n)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hraw
  have hlog := (Real.continuousAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto.comp hratio
  have hSratio : Tendsto (fun n=>Phase.S (fillerK Z) n/Z n) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub (hlog.mul hZ.inv_tendsto_atTop)
    simp only [log_one,zero_mul,sub_zero] at H
    apply H.congr'
    filter_upwards [hT1,hZ.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n ht hz hn
    have htR : 0<(fillerT Z n:ℝ) := by exact_mod_cast (show 0<fillerT Z n by omega)
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    change 1-log ((fillerT Z n:ℝ)/exp (X n-Z n))*(Z n)⁻¹=Phase.S (fillerK Z) n/Z n
    unfold Phase.S fillerK excess
    rw [Nat.add_sub_cancel_left,Real.log_div htR.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_div hnR.ne' htR.ne']
    dsimp [X]
    field_simp [hz.ne']
    ring
  refine ⟨?_,hSratio⟩
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hZ)
  have hTdensity : Tendsto (fun n=>(fillerT Z n:ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n=>by positivity)) ?_ he
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).mpr
    have H : (fillerT Z n:ℝ)≤exp (X n-Z n) := Nat.floor_le (by positivity)
    unfold X at H
    rw [Real.exp_sub,Real.exp_log hnR] at H
    change (fillerT Z n:ℝ)≤exp (-Z n)*(n:ℝ)
    rw [Real.exp_neg,mul_comm,←div_eq_mul_inv]
    exact H
  have hK := Param.prime_counting_density_zero.add hTdensity
  simp only [zero_add] at hK
  filter_upwards [hT1,hK.eventually_lt_const (show (0:ℝ)<1 by norm_num),eventually_gt_atTop (0:ℕ)] with n hT hK hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have J : (fillerK Z n:ℝ)/n<1 := by simpa [fillerK,Nat.cast_add,add_div] using hK
  have K := (div_lt_iff₀ hnR).mp J
  refine ⟨by unfold fillerK; omega,?_⟩
  rw [one_mul] at K
  exact_mod_cast K.le

/-- Transfer any proposed positive sparse deficit to a genuine integer excess. -/
theorem filler_growth {Z : ℕ→ℝ}
    (hZL:Tendsto (fun n=>Z n/L n) atTop atTop)
    (hZX:Tendsto (fun n=>Z n/X n) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,n.primeCounting<fillerK Z n ∧ fillerK Z n≤n) ∧
    Tendsto (fun n=>Phase.S (fillerK Z) n/L n) atTop atTop ∧
    Tendsto (fun n=>Phase.S (fillerK Z) n/X n) atTop (𝓝 0) ∧
    Tendsto (fun n=>Phase.S (fillerK Z) n/Z n) atTop (𝓝 1) := by
  have hZ : Tendsto Z atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ L_tendsto
    filter_upwards [hZL.eventually_ge_atTop 1,L_tendsto.eventually_gt_atTop 0] with n hn hL
    simpa using (le_div_iff₀ hL).mp hn
  obtain ⟨hk,hr⟩ := filler_properties hZ hZX
  have hSL : Tendsto (fun n=>Phase.S (fillerK Z) n/L n) atTop atTop := by
    apply (hr.pos_mul_atTop one_pos hZL).congr'
    filter_upwards [hZ.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hSX : Tendsto (fun n=>Phase.S (fillerK Z) n/X n) atTop (𝓝 0) := by
    apply (show Tendsto (fun n=>Phase.S (fillerK Z) n/Z n*(Z n/X n)) atTop (𝓝 0) by simpa using hr.mul hZX).congr'
    filter_upwards [hZ.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  exact ⟨hk,hSL,hSX,hr⟩

/-- A canonical integer filler for the positive critical scale. -/
noncomputable def criticalZ (gamma:ℝ) (n:ℕ) : ℝ := sqrt (gamma*X n*L n)
/-- A canonical supercritical filler (H/L diverges only at logarithmic speed). -/
noncomputable def supercriticalZ (n:ℕ) : ℝ := sqrt (X n*(L n)^2)
/-- A canonical subcritical filler. -/
noncomputable def subcriticalZ (n:ℕ) : ℝ := (L n)^2

theorem LX_zero : Tendsto (fun n=>L n/X n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero

theorem L_power_X_zero (j:ℕ) : Tendsto (fun n=>L n^j/X n) atTop (𝓝 0) := by
  simpa [L,Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp X_tendsto

theorem XL_top : Tendsto (fun n=>X n/L n) atTop atTop := by
  have H : Tendsto (fun n=>L n/X n) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨LX_zero,?_⟩
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    exact div_pos hL hX
  apply (tendsto_inv_nhdsGT_zero.comp H).congr
  intro n
  simp [inv_div]

theorem criticalZ_shape {gamma:ℝ} (hg:0<gamma) :
    Tendsto (fun n=>criticalZ gamma n/L n) atTop atTop ∧
    Tendsto (fun n=>criticalZ gamma n/X n) atTop (𝓝 0) ∧
    Tendsto (fun n=>H (criticalZ gamma) n/L n) atTop (𝓝 gamma) := by
  have h1 : Tendsto (fun n=>sqrt (gamma*(X n/L n))) atTop atTop := Real.tendsto_sqrt_atTop.comp (XL_top.const_mul_atTop hg)
  have h2 : Tendsto (fun n=>sqrt (gamma*(L n/X n))) atTop (𝓝 0) := by simpa using (LX_zero.const_mul gamma).sqrt
  refine ⟨?_,?_,?_⟩
  · apply h1.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold criticalZ
    calc
      _ = sqrt ((gamma*X n*L n)/(L n)^2) := by congr 1; field_simp [hL.ne']
      _ = _ := by rw [Real.sqrt_div (by positivity),Real.sqrt_sq hL.le]
  · apply h2.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold criticalZ
    calc
      _ = sqrt ((gamma*X n*L n)/(X n)^2) := by congr 1; field_simp [hX.ne']
      _ = _ := by rw [Real.sqrt_div (by positivity),Real.sqrt_sq hX.le]
  · apply tendsto_const_nhds.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold H criticalZ
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hL.ne',hX.ne']

theorem supercriticalZ_shape :
    Tendsto (fun n=>supercriticalZ n/L n) atTop atTop ∧
    Tendsto (fun n=>supercriticalZ n/X n) atTop (𝓝 0) ∧
    Tendsto (fun n=>H supercriticalZ n/L n) atTop atTop := by
  refine ⟨?_,?_,?_⟩
  · apply (Real.tendsto_sqrt_atTop.comp X_tendsto).congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold supercriticalZ
    change sqrt (X n)=sqrt (X n*(L n)^2)/L n
    calc
      _ = sqrt ((X n*(L n)^2)/(L n)^2) := by congr 1; field_simp [hL.ne']
      _ = _ := by rw [Real.sqrt_div (by positivity),Real.sqrt_sq hL.le]
  · apply (show Tendsto (fun n=>sqrt (L n^2/X n)) atTop (𝓝 0) by simpa using (L_power_X_zero 2).sqrt).congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold supercriticalZ
    calc
      _ = sqrt ((X n*(L n)^2)/(X n)^2) := by congr 1; field_simp [hX.ne']
      _ = _ := by rw [Real.sqrt_div (by positivity),Real.sqrt_sq hX.le]
  · apply L_tendsto.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold H supercriticalZ
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hL.ne',hX.ne']

theorem subcriticalZ_shape :
    Tendsto (fun n=>subcriticalZ n/L n) atTop atTop ∧
    Tendsto (fun n=>subcriticalZ n/X n) atTop (𝓝 0) ∧
    Tendsto (fun n=>H subcriticalZ n/L n) atTop (𝓝 0) := by
  refine ⟨?_,L_power_X_zero 2,?_⟩
  · apply L_tendsto.congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0] with n hL
    unfold subcriticalZ; field_simp [hL.ne']
  · apply (L_power_X_zero 3).congr'
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold H subcriticalZ
    field_simp [hL.ne',hX.ne']

#print axioms filler_growth
#print axioms criticalZ_shape
#print axioms supercriticalZ_shape
#print axioms subcriticalZ_shape
end Erdos983Intermediate.Growth
