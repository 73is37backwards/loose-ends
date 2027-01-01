module
public import problems.kucheriaviy_log_density.lean.DyadicMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter
open scoped Topology

theorem sqrtNat_cast_tendsto : Tendsto (fun n : ℕ => (n.sqrt:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k^2)] with n hn
  exact Nat.le_sqrt'.2 hn

theorem shellError_sqrt_tendsto : Tendsto (fun t : ℕ => shellErrorBound t t.sqrt) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hK := sqrtNat_cast_tendsto
  have hKi : Tendsto (fun n : ℕ => 1/(n.sqrt:ℝ)) atTop (𝓝 0) := by simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hK
  have hA : Tendsto (fun n : ℕ => (n.sqrt:ℝ)/n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKi
    · exact Eventually.of_forall fun _ => by positivity
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hk : 1≤n.sqrt := Nat.le_sqrt'.2 (by simpa using hn)
      have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hk0 : 0<(n.sqrt:ℝ) := by exact_mod_cast (show 0<n.sqrt by omega)
      exact (div_le_div_iff₀ hn0 hk0).mpr (by exact_mod_cast (show n.sqrt*n.sqrt≤1*n by simpa using Nat.sqrt_le n))
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hB : Tendsto (fun n : ℕ => 1/((n:ℝ)*Real.log 2)^2) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp (hN.atTop_mul_const hlog2)
    simpa [one_div,←inv_pow,mul_comm,Function.comp_def] using hi.pow 2
  have hSqrt := Real.tendsto_sqrt_atTop.comp hN
  have hCSqrt : Tendsto (fun n : ℕ => Real.log (n:ℝ)/Real.sqrt n) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using ((isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero.comp hN)
  have hConst : Tendsto (fun n : ℕ => Real.log 4 / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hSqrt
  have hPoly : Tendsto (fun n : ℕ => Real.log (4*(n:ℝ)^3)/Real.sqrt n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.log 4 / Real.sqrt n + 3*(Real.log n/Real.sqrt n)) atTop (𝓝 0) := by simpa using hConst.add (hCSqrt.const_mul 3)
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (pow_ne_zero _ hn0.ne'),Real.log_pow]
    ring
  have hC : Tendsto (fun n : ℕ => Real.log (4*(n:ℝ)^3)/(n.sqrt:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hPoly.const_mul 2)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn' : (1:ℝ)≤n := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg (by nlinarith [one_le_pow₀ (n:=3) hn'])) (by positivity)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn' : (1:ℝ)≤n := by exact_mod_cast hn
      have hn0 : 0<(n:ℝ) := by linarith
      have hk : 1≤n.sqrt := Nat.le_sqrt'.2 (by simpa using hn)
      have hk' : (1:ℝ)≤n.sqrt := by exact_mod_cast hk
      have hk0 : 0<(n.sqrt:ℝ) := by linarith
      have hroot : Real.sqrt (n:ℝ)≤2*(n.sqrt:ℝ) := by
        apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
        have hsq : (n:ℝ)<((n.sqrt:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n)
        nlinarith [mul_nonneg (show 0≤(n.sqrt:ℝ)-1 by linarith) (show 0≤3*(n.sqrt:ℝ)+1 by positivity)]
      have hlog : 0≤Real.log (4*(n:ℝ)^3) := Real.log_nonneg (by nlinarith [one_le_pow₀ (n:=3) hn'])
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hk0 (Real.sqrt_pos.mpr hn0)).mpr
      nlinarith only [mul_nonneg hlog (sub_nonneg.mpr hroot)]
  have hD : Tendsto (fun n : ℕ => (1/((n:ℝ)*Real.log 2)^2)/(n.sqrt:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    · exact Eventually.of_forall fun _ => by positivity
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hk : (1:ℝ)≤n.sqrt := by exact_mod_cast (Nat.le_sqrt'.2 (by simpa using hn) : 1≤n.sqrt)
      exact (div_le_iff₀ (by linarith : 0<(n.sqrt:ℝ))).mpr (by nlinarith [mul_nonneg (show 0≤1/((n:ℝ)*Real.log 2)^2 by positivity) (sub_nonneg.mpr hk)])
  have h : Tendsto (fun n : ℕ => 3*(6*((n.sqrt:ℝ)/n) + 1/((n:ℝ)*Real.log 2)^2 + 2*(Real.log (4*(n:ℝ)^3)/(n.sqrt:ℝ) + (1/((n:ℝ)*Real.log 2)^2)/(n.sqrt:ℝ)))) atTop (𝓝 0) := by simpa using (((hA.const_mul 6).add hB).add ((hC.add hD).const_mul 2)).const_mul 3
  apply h.congr
  intro n
  unfold shellErrorBound
  ring

theorem dyadic_roughMass_ratio_limit (rs : RosserSchoenfeldBounds) (N t j : ℕ→ℕ) (z : ℕ→ℝ)
    (hz : ∀ᶠ n in atTop, 0≤z n ∧ z n≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ n in atTop, (t n)^4≤dyad (N n))
    (hj : ∀ᶠ n in atTop, j n≤2*(dyad (N n)/t n)) :
    Tendsto (fun n => roughMassCutoff (z n) (2^(dyad (N n)/ (t n)^3)) (N n/2^(j n)) /
      roughMassCutoff (z n) (2^(dyad (N n)/(t n)^3)) (N n)) atTop (𝓝 1) := by
  have ht10 := ht.eventually_ge_atTop 10
  let Y (n : ℕ) := 2^(dyad (N n)/(t n)^3)
  let M (n : ℕ) := N n/2^(j n)
  let R (n : ℕ) := roughMassCutoff (z n) (Y n) (N n)
  let S (n : ℕ) := roughMassCutoff (z n) (Y n) (M n)
  have he : Tendsto (fun n => shellErrorBound (t n) (t n).sqrt) atTop (𝓝 0) := shellError_sqrt_tendsto.comp ht
  have hlowlim : Tendsto (fun n => (1:ℝ)-shellErrorBound (t n) (t n).sqrt) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub he
  change Tendsto (fun n => S n/R n) atTop (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim tendsto_const_nhds
  · filter_upwards [hz,ht10,hL,hj] with n hzn htn hLn hjn
    have hN : 1≤N n := by
      by_contra! h
      have heq : N n=0 := by omega
      simp [heq,dyad,Nat.log_zero_right] at hLn
      omega
    have hK : 0<(t n).sqrt := (Nat.le_sqrt'.2 (show 1^2≤t n by omega))
    have hb := dyadic_roughShell_bound rs hzn.1 hzn.2 (N n) (t n) (t n).sqrt (j n) htn hLn hK (Nat.sqrt_le_self _) hjn
    have hR : 0<R n := lt_of_lt_of_le zero_lt_one (roughMass_one_le hzn.1 (Y n) (N n) hN)
    change R n-S n ≤ shellErrorBound (t n) (t n).sqrt * R n at hb
    apply (le_div_iff₀ hR).mpr
    linarith only [hb, show (1-shellErrorBound (t n) (t n).sqrt)*R n = R n-shellErrorBound (t n) (t n).sqrt * R n by ring]
  · filter_upwards [hz,ht10,hL] with n hzn htn hLn
    have hN : 1≤N n := by
      by_contra! h
      have heq : N n=0 := by omega
      simp [heq,dyad,Nat.log_zero_right] at hLn
      omega
    have hR : 0<R n := lt_of_lt_of_le zero_lt_one (roughMass_one_le hzn.1 (Y n) (N n) hN)
    exact (div_le_one hR).mpr (roughMass_mono hzn.1 (Nat.div_le_self _ _))

/-- The good rough cores (at the smaller cutoff and with bounded rank) carry asymptotically all mass. -/
theorem dyadic_roughGoodMass_ratio_limit (rs : RosserSchoenfeldBounds) (N t j H : ℕ→ℕ) (z : ℕ→ℝ)
    (hz : ∀ᶠ n in atTop, 0≤z n ∧ z n≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ n in atTop, (t n)^4≤dyad (N n))
    (hj : ∀ᶠ n in atTop, j n≤2*(dyad (N n)/t n))
    (hMoment : Tendsto (fun n => roughMomentCoefficient (z n) (t n)/((H n:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun n => roughGoodMass (z n) (2^(dyad (N n)/(t n)^3)) (N n/2^(j n)) (H n) /
      roughMassCutoff (z n) (2^(dyad (N n)/(t n)^3)) (N n)) atTop (𝓝 1) := by
  have ht10 := ht.eventually_ge_atTop 10
  let Y (n : ℕ) := 2^(dyad (N n)/(t n)^3)
  let M (n : ℕ) := N n/2^(j n)
  let R (n : ℕ) := roughMassCutoff (z n) (Y n) (N n)
  let S (n : ℕ) := roughGoodMass (z n) (Y n) (M n) (H n)
  let Err (n : ℕ) := shellErrorBound (t n) (t n).sqrt + roughMomentCoefficient (z n) (t n)/((H n:ℝ)+1)
  have hlowlim : Tendsto (fun n => (1:ℝ)-Err n) atTop (𝓝 1) := by
    have he := (shellError_sqrt_tendsto.comp ht).add hMoment
    simpa [Err] using tendsto_const_nhds.sub he
  change Tendsto (fun n => S n/R n) atTop (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim tendsto_const_nhds
  · filter_upwards [hz,ht10,hL,hj] with n hzn htn hLn hjn
    have hN : 1≤N n := by
      by_contra! h
      have heq : N n=0 := by omega
      simp [heq,dyad,Nat.log_zero_right] at hLn
      omega
    have hK : 0<(t n).sqrt := (Nat.le_sqrt'.2 (show 1^2≤t n by omega))
    have hb := dyadic_roughGoodMass_bound rs hzn.1 hzn.2 (N n) (t n) (t n).sqrt (j n) (H n) htn hLn hK (Nat.sqrt_le_self _) hjn
    have hR : 0<R n := lt_of_lt_of_le zero_lt_one (roughMass_one_le hzn.1 (Y n) (N n) hN)
    change R n-S n ≤ Err n*R n at hb
    apply (le_div_iff₀ hR).mpr
    linarith only [hb, show (1-Err n)*R n = R n-Err n*R n by ring]
  · filter_upwards [hz,ht10,hL] with n hzn htn hLn
    have hN : 1≤N n := by
      by_contra! h
      have heq : N n=0 := by omega
      simp [heq,dyad,Nat.log_zero_right] at hLn
      omega
    have hR : 0<R n := lt_of_lt_of_le zero_lt_one (roughMass_one_le hzn.1 (Y n) (N n) hN)
    exact (div_le_one hR).mpr (roughGoodMass_le hzn.1 (Y n) (M n) (N n) (H n) (Nat.div_le_self _ _))

end
end Kucheriaviy
