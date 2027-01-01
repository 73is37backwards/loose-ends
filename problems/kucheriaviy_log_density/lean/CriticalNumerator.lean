module
public import problems.kucheriaviy_log_density.lean.CriticalMaximum
public import problems.kucheriaviy_log_density.lean.CriticalDenominator

@[expose] public section

namespace Kucheriaviy
noncomputable section
open Filter Finset
open scoped Topology

def cutN (N : ℕ) : ℕ := N/2^rankCut N

def cutGoodMass (z : ℕ→ℝ) (N : ℕ) : ℝ := ∑ m∈goodOdds (cutN N) (rankCut N),weight (z N) m

theorem cut_dyad_ratio : Tendsto (fun N : ℕ => (dyad (cutN N):ℝ)/(dyad N:ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub rankCut_ratio_zero
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hN
  unfold cutN
  rw [dyad_div,Nat.cast_sub (show rankCut N≤dyad N from Nat.sqrt_le_self (dyad N))]
  field_simp [show (dyad N:ℝ)≠0 by exact_mod_cast hN.ne']

theorem odd_at_self_limit {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (fun N : ℕ=>oddWeightSum (z N) N/(dyad N:ℝ)^2) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [critical_odd_profile hz ha hO hC hbig (ε/2) (by linarith),dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hprof hK
  have hp := hprof N le_rfl
  rw [div_self (by exact_mod_cast hK.ne' : (dyad N:ℝ)≠0),one_pow,mul_one] at hp
  rw [Real.dist_eq]
  linarith

theorem odd_at_cut_limit {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (fun N : ℕ=>oddWeightSum (z N) (cutN N)/(dyad N:ℝ)^2) atTop (𝓝 c) := by
  have htarget := (cut_dyad_ratio.pow 2).const_mul c
  simp only [one_pow,mul_one] at htarget
  have hd : Tendsto (fun N=>oddWeightSum (z N) (cutN N)/(dyad N:ℝ)^2-c*((dyad (cutN N):ℝ)/(dyad N:ℝ))^2) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [critical_odd_profile hz ha hO hC hbig (ε/2) (by linarith)] with N hp
    have h := hp (cutN N) (Nat.div_le_self _ _)
    rw [Real.dist_eq,sub_zero]
    linarith
  simpa only [zero_add,sub_add_cancel] using hd.add htarget

theorem cut_good_limit {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (fun N : ℕ=>cutGoodMass z N/(dyad N:ℝ)^2) atTop (𝓝 c) := by
  have hodd := odd_at_cut_limit hz ha hO hC hbig
  have hbad : Tendsto (fun N : ℕ=>(∑ m∈badOdds (cutN N) (rankCut N),weight (z N) m)/(dyad N:ℝ)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (actual_rank_tail_zero hC hbig)
    · exact Eventually.of_forall (fun N=>div_nonneg (sum_nonneg (fun _ _=>weight_nonneg (hz N).le _)) (by positivity))
    · filter_upwards [(tendsto_order.1 (critical_z_tends_two hz ha)).2 (9/4) (by norm_num)] with N hN
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := bad_tail_bound (z:=z N) (z':=5/2) (q:=9/10) (hz N).le (by norm_num) (by norm_num) (by norm_num) (by linarith : z N/(5/2:ℝ)≤9/10) (cutN N) (rankCut N)
      exact h.trans (mul_le_mul_of_nonneg_left (oddWeight_mono (by norm_num) (Nat.div_le_self _ _) ) (by positivity))
  have h := hodd.sub hbad
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [] with N
  rw [←sub_div,←good_bad_sum (z N) (cutN N) (rankCut N),add_sub_cancel_right]
  rfl

def correction (z : ℕ→ℝ) (N : ℕ) : ℝ := max ((dyad N:ℝ)*(1-(z N/2)⁻¹)) 0

theorem correction_limit {z : ℕ→ℝ} {a : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a)) :
    Tendsto (correction z) atTop (𝓝 (max a 0)) := by
  have hr : Tendsto (fun N=>z N/2) atTop (𝓝 1) := by simpa using (critical_z_tends_two hz ha).div_const 2
  have hleft := ha.div hr (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at hleft
  have hcenter : Tendsto (fun N=>(dyad N:ℝ)*(1-(z N/2)⁻¹)) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft ha
    · exact Eventually.of_forall (fun N=>by
        have hr0 : 0<z N/2 := by linarith [hz N]
        change criticalScale z N/(z N/2) ≤ _
        unfold criticalScale
        have h₁ := Real.add_one_le_exp (Real.log (z N/2))
        rw [Real.exp_log hr0] at h₁
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ (z N/2-1)/(z N/2) := div_le_div_of_nonneg_right (by linarith) hr0.le
          _ = 1-(z N/2)⁻¹ := by
            field_simp [(hz N).ne'])
    · exact Eventually.of_forall (fun N=>by
        have hr0 : 0<z N/2 := by linarith [hz N]
        unfold criticalScale
        have h₁ := Real.add_one_le_exp (-Real.log (z N/2))
        rw [Real.exp_neg,Real.exp_log hr0] at h₁
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact hcenter.max tendsto_const_nhds

def correctedMass (z : ℕ→ℝ) (N : ℕ) : ℝ :=
    maximumMass (z N) N/(dyad N:ℝ)^2-correction z N*(totalWeight (z N) N/(dyad N:ℝ)^3)

set_option maxHeartbeats 1000000 in
theorem corrected_mass_limit {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (correctedMass z) atTop (𝓝 c) := by
  have hself := odd_at_self_limit hz ha hO hC hbig
  have hr : Tendsto (fun N=>z N/2) atTop (𝓝 1) := by simpa using (critical_z_tends_two hz ha).div_const 2
  have hsuper := hself.div hr (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at hsuper
  have hfill := (critical_rank_power hz ha).mul (cut_good_limit hz ha hO hC hbig)
  simp only [one_mul] at hfill
  have hlow := hfill.min hsuper
  have hhigh := hself.max hsuper
  rw [min_self] at hlow
  rw [max_self] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  all_goals
    filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hK
    have hKR : (dyad N:ℝ)≠0 := by exact_mod_cast hK.ne'
    have hr0 : 0<z N/2 := by linarith [hz N]
    by_cases hside : 2≤z N
  · have hc : correction z N=(dyad N:ℝ)*(1-(z N/2)⁻¹) := by
      apply max_eq_left
      have hx : (z N/2)⁻¹≤1 := (inv_le_one₀ hr0).2 (by linarith)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    have he : correctedMass z N=(oddWeightSum (z N) N/(dyad N:ℝ)^2)/(z N/2) := by
      unfold correctedMass
      rw [hc,maximum_supercritical_formula hside]
      field_simp [hKR,hr0.ne']
      ring
    rw [he]
    exact min_le_right _ _
  · have hz2 : z N≤2 := le_of_not_ge hside
    have hc : correction z N=0 := by
      apply max_eq_right
      have hx : 1≤(z N/2)⁻¹ := (one_le_inv₀ hr0).2 (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
    unfold correctedMass
    rw [hc,zero_mul,sub_zero]
    apply (min_le_left _ _).trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (maximum_subcritical_lower (hz N).le hz2 N (rankCut N)) (by positivity)
  · have hc : correction z N=(dyad N:ℝ)*(1-(z N/2)⁻¹) := by
      apply max_eq_left
      have hx : (z N/2)⁻¹≤1 := (inv_le_one₀ hr0).2 (by linarith)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hx)
    have he : correctedMass z N=(oddWeightSum (z N) N/(dyad N:ℝ)^2)/(z N/2) := by
      unfold correctedMass
      rw [hc,maximum_supercritical_formula hside]
      field_simp [hKR,hr0.ne']
      ring
    rw [he]
    exact le_max_right _ _
  · have hz2 : z N≤2 := le_of_not_ge hside
    have hc : correction z N=0 := by
      apply max_eq_right
      have hx : 1≤(z N/2)⁻¹ := (one_le_inv₀ hr0).2 (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
    unfold correctedMass
    rw [hc,zero_mul,sub_zero]
    exact (div_le_div_of_nonneg_right (maximum_subcritical_upper (hz N).le hz2 N) (by positivity)).trans (le_max_left _ _)

/-- The transition on the entire critical scale, from either side. -/
theorem critical_window_dyad {z : ℕ→ℝ} {a c C : ℝ} (hz : ∀ N,0<z N) (ha : Tendsto (criticalScale z) atTop (𝓝 a))
    (hc : 0<c) (hO : Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 c))
    (hC : 0<C) (hbig : ∀ᶠ N : ℕ in atTop, oddWeightSum (5/2) N≤C*((dyad N:ℝ)+1)^3) :
    Tendsto (fun N : ℕ=>(dyad N:ℝ)*maximumDensity (z N) N) atTop (𝓝 (max a 0+1/criticalIntegral a)) := by
  have hden := critical_denominator_limit hz ha hO hC hbig
  have hnum := corrected_mass_limit hz ha hO hC hbig
  have hcorr := correction_limit hz ha
  have hp : 0<c*criticalIntegral a := mul_pos hc (criticalIntegral_pos a)
  have h := hcorr.add (hnum.div hden hp.ne')
  rw [show c/(c*criticalIntegral a)=1/criticalIntegral a by field_simp [hc.ne', (criticalIntegral_pos a).ne']] at h
  apply h.congr'
  filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ)),(tendsto_order.1 hden).1 0 hp] with N hK hdenN
  have hKR : (dyad N:ℝ)≠0 := by exact_mod_cast hK.ne'
  have htotal : totalWeight (z N) N≠0 := by intro he; simp [he] at hdenN
  change correction z N + correctedMass z N/(totalWeight (z N) N/(dyad N:ℝ)^3) = (dyad N:ℝ)*maximumDensity (z N) N
  unfold correctedMass maximumDensity
  field_simp [hKR,htotal]
  ring

end
end Kucheriaviy
