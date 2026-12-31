module
public import problems.erdos_0983.lean.growth.PolyNumeric
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

theorem poly_log_n : Tendsto (fun n:ℕ=>log (n:ℝ)/X n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [X_tendsto.eventually_gt_atTop 0] with n hn
  exact (div_self hn.ne').symm

theorem poly_y_top {β:ℝ} (hβ:0<β) : Tendsto (polyY β) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (X_tendsto.const_mul_atTop hβ))

theorem poly_R_scale {β:ℝ} (hβ:0<β) (l:ℕ) :
    Tendsto (fun n=>log (polyR β l n:ℝ)/X n) atTop (𝓝 β) := by
  obtain ⟨hy,hYL⟩ := poly_power_floor_scale hβ
  have hy0 : ∀ᶠ n in atTop,0<(polyY β n:ℝ) := by filter_upwards [hy] with n hn; exact_mod_cast (show 0<polyY β n by exact zero_lt_two.trans_le hn)
  have hc : (0:ℝ)<(8*(4*l+2):ℕ) := by positivity
  have H := poly_log_mul (f:=fun _=>(8*(4*l+2):ℕ)) (g:=fun n=>(polyY β n:ℝ))
    (Eventually.of_forall (fun _=>hc)) hy0 (poly_log_const _) hYL
  simpa [polyR,Nat.cast_mul] using H

theorem poly_r_scale {β:ℝ} (hβ:0<β) (l:ℕ) :
    Tendsto (fun n=>log ((2*polyR β l n:ℕ):ℝ)/X n) atTop (𝓝 β) := by
  have hR0 : ∀ᶠ n in atTop,0<(polyR β l n:ℝ) := by
    filter_upwards [(poly_y_top hβ).eventually_gt_atTop 0] with n hn
    unfold polyR; positivity
  have H := poly_log_mul (f:=fun _=>(2:ℝ)) (g:=fun n=>(polyR β l n:ℝ))
    (Eventually.of_forall (fun _=>by norm_num)) hR0 (poly_log_const _) (poly_R_scale hβ l)
  simpa [Nat.cast_mul] using H

theorem poly_log_L_norm : Tendsto (fun n=>log (100*L n)/X n) atTop (𝓝 0) := by
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) := (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hlogL : Tendsto (fun n=>log (L n)/X n) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hLX
    · filter_upwards [L_tendsto.eventually_ge_atTop 1,X_tendsto.eventually_gt_atTop 0] with n hL hx
      exact div_nonneg (Real.log_nonneg hL) hx.le
    · filter_upwards [L_tendsto.eventually_ge_atTop 1,X_tendsto.eventually_gt_atTop 0] with n hL hx
      exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (show 0<L n by linarith)]) hx.le
  have H := poly_log_mul (f:=fun _=>(100:ℝ)) (g:=L) (Eventually.of_forall (fun _=>by norm_num)) (L_tendsto.eventually_gt_atTop 0) (poly_log_const _) hlogL
  simpa using H

theorem poly_K_scale {β:ℝ} (hβ:0<β) :
    (∀ᶠ n in atTop,1≤sampleK n (polyY β n) ∧ sampleK n (polyY β n)≤polyY β n) ∧
    Tendsto (fun n=>log (sampleK n (polyY β n))/X n) atTop (𝓝 β) := by
  obtain ⟨hy,hYL⟩ := poly_power_floor_scale hβ
  change Tendsto (fun n=>log (polyY β n:ℝ)/X n) atTop (𝓝 β) at hYL
  have hy0 : ∀ᶠ n in atTop,0<(polyY β n:ℝ) := by filter_upwards [hy] with n hn; exact_mod_cast (show 0<polyY β n by exact zero_lt_two.trans_le hn)
  have h100L : ∀ᶠ n in atTop,0<100*L n := by filter_upwards [L_tendsto.eventually_gt_atTop 0] with n hn; positivity
  have hlt := poly_log_lt hβ h100L hy0 poly_log_L_norm hYL
  refine ⟨?_,?_⟩
  · filter_upwards [hlt,L_tendsto.eventually_ge_atTop 1] with n hl hL
    unfold sampleK
    exact ⟨(le_div_iff₀ (by positivity : 0<100*L n)).mpr (by linarith),div_le_self (by positivity) (by linarith)⟩
  · apply (show Tendsto (fun n=>log (polyY β n:ℝ)/X n-log (100*L n)/X n) atTop (𝓝 β) by simpa using hYL.sub poly_log_L_norm).congr'
    filter_upwards [hy0,h100L] with n hn hL
    unfold sampleK; rw [Real.log_div hn.ne' hL.ne',sub_div]

theorem poly_weight_cap_eventual {β:ℝ} (hβ:0<β) (hmert:Param.PublishedTwoSidedMertens) :
    ∀ᶠ n in atTop, ∑ p∈roughPool n (polyY β n),sampleK n (polyY β n)/(p:ℝ)≤((polyY β n/2:ℕ):ℝ)/4 := by
  obtain ⟨D,hD,hM⟩ := hmert
  let y := polyY β
  let K := fun n=>sampleK n (y n)
  have hM' : ∀ᶠ n:ℕ in atTop, ∑ p∈n.primesLE,(1:ℝ)/(Nat.cast p:ℝ)≤L n+D := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact (hM n hn).2
  filter_upwards [(poly_y_top hβ).eventually_ge_atTop 2,L_tendsto.eventually_ge_atTop (max 1 D),hM', (poly_K_scale hβ).1] with n hy hLn hM' hK
  change 2≤y n at hy
  have hL1 := (le_max_left _ _).trans hLn
  have hLD := (le_max_right _ _).trans hLn
  change ∑ p∈roughPool n (y n),K n/(p:ℝ)≤((y n/2:ℕ):ℝ)/4
  calc
    _ = K n*∑ p∈roughPool n (y n),(1:ℝ)/(p:ℝ) := by rw [mul_sum]; apply sum_congr rfl; intro p hp; ring
    _ ≤ K n*∑ p∈n.primesLE,(1:ℝ)/(p:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by have := hK.1; dsimp [K,y] at *; linarith)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _=>by positivity)
    _ ≤ K n*(L n+D) := mul_le_mul_of_nonneg_left hM' (by have := hK.1; dsimp [K,y] at *; linarith)
    _ ≤ K n*(2*L n) := mul_le_mul_of_nonneg_left (by linarith) (by have := hK.1; dsimp [K,y] at *; linarith)
    _ = (y n:ℝ)/50 := by dsimp [K,sampleK]; field_simp; ring
    _ ≤ _ := by
      have J : (y n:ℝ)≤2*((y n/2:ℕ):ℝ)+1 := by exact_mod_cast (show y n≤2*(y n/2)+1 by omega)
      have H : (1:ℝ)≤((y n/2:ℕ):ℝ) := by exact_mod_cast (show 1≤y n/2 by omega)
      linarith

#print axioms poly_K_scale
#print axioms poly_weight_cap_eventual
end Erdos983Intermediate.Growth
