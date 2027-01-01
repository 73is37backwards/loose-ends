module
public import problems.kucheriaviy_log_density.lean.SupercriticalFinite
public import problems.kucheriaviy_log_density.lean.SupercriticalEuler
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter
open scoped Topology

theorem fixed_odd_div_dyad_zero {z₀ : ℝ} (hz : 2<z₀) :
    Tendsto (fun N : ℕ => oddWeightSum z₀ N/(z₀/2)^dyad N) atTop (𝓝 0) := by
  obtain ⟨α,β,hα,hαβ,h3,h2⟩ := exists_supercritical_exponents hz
  obtain ⟨C,hC,hbound⟩ := oddWeightSum_power_bound hα (by linarith : 0<z₀) h3
  have hβ : 0<β := hα.trans hαβ
  have hlim : Tendsto (fun N : ℕ => C*(2:ℝ)^β*(N:ℝ)^(α-β)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show 0<β-α by linarith)).comp
      tendsto_natCast_atTop_atTop
    have hh' : Tendsto (fun N : ℕ => (N:ℝ)^(α-β)) atTop (𝓝 0) := by
      convert hh using 1
      funext N
      congr 1; ring
    simpa using tendsto_const_nhds.mul hh'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with N
    exact div_nonneg (sum_nonneg (fun a _ => weight_nonneg (by linarith) a)) (by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hp : (N:ℝ)≤(2:ℝ)^(dyad N+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
    have hpβ := Real.rpow_le_rpow (by positivity : 0≤(N:ℝ)) hp hβ.le
    have hpow : ((2:ℝ)^(dyad N+1))^β=(2:ℝ)^β * ((2:ℝ)^β)^dyad N := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2), pow_succ']
    rw [hpow] at hpβ
    have hpbase := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^β) h2.le (dyad N)
    have hNβ : (N:ℝ)^β ≤ (2:ℝ)^β * (z₀/2)^dyad N :=
      hpβ.trans (mul_le_mul_of_nonneg_left hpbase (by positivity))
    have h1 : 0<(z₀/2)^dyad N := by positivity
    have h2' : 0<(N:ℝ)^β := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    calc
      _ ≤ C*(N:ℝ)^α/(z₀/2)^dyad N :=
        div_le_div_of_nonneg_right (hbound z₀ (by linarith) le_rfl N) h1.le
      _ ≤ C*(2:ℝ)^β*(N:ℝ)^α/(N:ℝ)^β := by
        apply (div_le_div_iff₀ h1 h2').2
        have hmul := mul_le_mul_of_nonneg_left hNβ (show 0≤C*(N:ℝ)^α by positivity)
        nlinarith only [hmul]
      _ = _ := by
        rw [Real.rpow_sub (by exact_mod_cast (show 0<N by omega))]
        ring

/-- Uniform vanishing of the odd/top mass ratio away from the critical value 2. -/
theorem supercritical_away_ratio_zero {ι : Type*} {l : Filter ι} (z : ι→ℝ) (N : ι→ℕ)
    (hN : Tendsto N l atTop) {z₀ : ℝ} (hz₀ : 2<z₀)
    (hz : ∀ᶠ i in l, z₀≤z i) :
    Tendsto (fun i => oddWeightSum (z i) (N i) / maximumMass (z i) (N i)) l (𝓝 0) := by
  have hlim := (fixed_odd_div_dyad_zero hz₀).comp hN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [hz,(tendsto_atTop.1 hN) 1] with i hzi hNi
    exact div_nonneg (sum_nonneg (fun a _ => weight_nonneg (by linarith) a))
      (le_trans zero_le_one (maximumMass_one_le _ (by omega)))
  · filter_upwards [hz,(tendsto_atTop.1 hN) 1] with i hzi hNi
    calc
      _ ≤ oddWeightSum (z i) (N i) / (z i/2)^dyad (N i) := by
        apply div_le_div_of_nonneg_left
        · exact sum_nonneg fun a _ => weight_nonneg (by linarith) a
        · exact pow_pos (by linarith : 0<z i/2) _
        · exact supercritical_dyad_lower (by linarith) (by omega)
      _ ≤ _ := odd_div_dyad_antitone (by linarith) hzi _

theorem oddWeightSum_one_le {z : ℝ} (hz : 0≤z) {N : ℕ} (hN : 0<N) :
    1 ≤ oddWeightSum z N := by
  unfold oddWeightSum
  have h := single_le_sum (f:=weight z) (fun a _ => weight_nonneg hz a)
    (show 1 ∈ (Icc 1 N).filter Odd by simp; omega)
  simpa [weight,Omega] using h

/-- Near 2 from above, an adaptive small dyadic truncation is sufficient:
a vanishing relative loss of odd mass and a diverging chain factor yield
the same odds/top limit.  The truncation follows from the rough shell estimate. -/
theorem supercritical_near_ratio_zero {ι : Type*} {l : Filter ι}
    (z : ι→ℝ) (N j : ι→ℕ)
    (hz : ∀ᶠ i in l, 2<z i) (hN : ∀ᶠ i in l, 0<N i)
    (hcut : Tendsto (fun i => oddWeightSum (z i) (N i/2^j i) /
      oddWeightSum (z i) (N i)) l (𝓝 1))
    (hpow : Tendsto (fun i => (z i/2)^j i) l atTop) :
    Tendsto (fun i => oddWeightSum (z i) (N i) / maximumMass (z i) (N i)) l (𝓝 0) := by
  have hlim : Tendsto (fun i => (2:ℝ)/(z i/2)^j i) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [hz,hN] with i hzi hNi
    exact div_nonneg (sum_nonneg (fun a _ => weight_nonneg (by linarith) a))
      (le_trans zero_le_one (maximumMass_one_le _ hNi))
  · filter_upwards [hz,hN,(tendsto_order.1 hcut).1 (1/2) (by norm_num)] with i hzi hNi hc
    have ho : 0<oddWeightSum (z i) (N i) :=
      lt_of_lt_of_le zero_lt_one (oddWeightSum_one_le (by linarith) hNi)
    have hw : 0<maximumMass (z i) (N i) :=
      lt_of_lt_of_le zero_lt_one (maximumMass_one_le _ hNi)
    have ht := supercritical_top_rank_lower hzi.le (N i) (j i)
    have hc' := (lt_div_iff₀ ho).1 hc
    have hm := mul_le_mul_of_nonneg_left hc'.le (show 0≤(z i/2)^j i by positivity)
    apply (div_le_div_iff₀ hw (by positivity : 0<(z i/2)^j i)).2
    nlinarith [hm.trans ht]

end
end Kucheriaviy
