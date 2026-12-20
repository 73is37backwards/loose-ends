module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! Asymptotic inversion of the factorial scale. -/

@[expose] public section


set_option autoImplicit false

open Filter Real
open scoped Nat Topology

namespace EdgeOrderedDiamond

/-- Least degree whose factorial is at least the vertex count. -/
noncomputable def inverseFactorial (n : ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, n ≤ k ! from ⟨n, Nat.self_le_factorial n⟩)

theorem inverseFactorial_upper (n : ℕ) : n ≤ (inverseFactorial n)! := by
  unfold inverseFactorial
  exact @Nat.find_spec (fun k : ℕ => n ≤ k !) _ ⟨n, Nat.self_le_factorial n⟩

theorem inverseFactorial_lower {n : ℕ} (hn : 2 ≤ n) : (inverseFactorial n - 1)! < n := by
  have hp : 0 < inverseFactorial n := by
    by_contra! hz
    have hz' : inverseFactorial n = 0 := by omega
    have h := inverseFactorial_upper n
    simp [hz'] at h
    omega
  by_contra! h
  have ht : inverseFactorial n - 1 < inverseFactorial n := by omega
  exact Nat.find_min _ ht h

theorem inverseFactorial_tendsto : Tendsto inverseFactorial atTop atTop := by
  refine tendsto_atTop.2 fun b => (eventually_gt_atTop b.factorial).mono ?_
  intro n hn
  by_contra! h
  exact (not_le_of_gt hn) ((inverseFactorial_upper n).trans (Nat.factorial_le h.le))

/-- The soft bounds on factorials sufficient for the inversion. -/
theorem inverse_factorial_log_bounds {k n : ℕ} (hk : 2 ≤ k)
    (hlo : (k-1)! < n) (hhi : n ≤ k !) :
    (k : ℝ) * log k - 2*k ≤ log n ∧ log n ≤ (k : ℝ) * log k := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hlog0 : 0 ≤ log (k : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hpi : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.one_le_pi_div_two])
  have hs := Stirling.le_log_factorial_stirling (show k ≠ 0 by omega)
  have hs' : (k : ℝ) * log k - k ≤ log (k ! : ℝ) := by linarith
  have hfact : log (k ! : ℝ) = log (k : ℝ) + log ((k-1)! : ℝ) := by
    have hf : k ! = k * (k-1)! := by
      calc
        k ! = (k - 1 + 1)! := congrArg Nat.factorial (by omega)
        _ = k * (k-1)! := by rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
    rw [hf, Nat.cast_mul, log_mul hkpos.ne' (by positivity)]
  have he : log (k : ℝ) ≤ k := by nlinarith [Real.log_le_sub_one_of_pos hkpos]
  constructor
  · have hl := log_le_log (x := ((k-1)! : ℝ)) (y := n)
      (by positivity) (by exact_mod_cast hlo.le)
    linarith
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (log_le_log hnpos (show (n : ℝ) ≤ (k ! : ℝ) by exact_mod_cast hhi)).trans
    have h := log_le_log (x := (k ! : ℝ)) (y := (k : ℝ)^k) (by positivity)
      (by exact_mod_cast Nat.factorial_le_pow k)
    simpa [log_pow] using h

/-- k(n) is asymptotic to log(n)/log(log(n)). -/
theorem inverse_factorial_log_asymptotic :
    Tendsto (fun n : ℕ => (inverseFactorial n : ℝ) / (log n / log (log n))) atTop (𝓝 1) := by
  let K (n : ℕ) : ℝ := inverseFactorial n
  let A (n : ℕ) : ℝ := log n / (K n * log (K n))
  have hK : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop.comp inverseFactorial_tendsto
  have hlogK : Tendsto (fun n => log (K n)) atTop atTop := tendsto_log_atTop.comp hK
  have hAlo : ∀ᶠ n : ℕ in atTop, 1 - 2 / log (K n) ≤ A n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 2]
      with n hn hk
    have hu := (inverse_factorial_log_bounds hk (inverseFactorial_lower hn)
      (inverseFactorial_upper n)).1
    have hk' : (1 : ℝ) < K n :=
      show (1 : ℝ) < (inverseFactorial n : ℝ) by
        exact_mod_cast (show 1 < inverseFactorial n by omega)
    have hlog := log_pos hk'
    have hKpos : 0 < K n := by linarith
    unfold A
    rw [le_div_iff₀ (mul_pos hKpos hlog)]
    calc
      _ = K n * log (K n) - 2*K n := by field_simp
      _ ≤ _ := hu
  have hAhi : ∀ᶠ n : ℕ in atTop, A n ≤ 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 2]
      with n hn hk
    have hu := (inverse_factorial_log_bounds hk (inverseFactorial_lower hn)
      (inverseFactorial_upper n)).2
    have hk' : (1 : ℝ) < K n :=
      show (1 : ℝ) < (inverseFactorial n : ℝ) by
        exact_mod_cast (show 1 < inverseFactorial n by omega)
    have hlog := log_pos hk'
    have hKpos : 0 < K n := by linarith
    unfold A
    rw [div_le_iff₀ (mul_pos hKpos hlog), one_mul]
    exact hu
  have hsmall : Tendsto (fun n => 2 / log (K n)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlogK
  have hloLim : Tendsto (fun n => 1 - 2 / log (K n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
  have hA : Tendsto A atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hloLim tendsto_const_nhds hAlo hAhi
  have hlogA : Tendsto (fun n => log (A n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hA
  have hlogA_ratio : Tendsto (fun n => log (A n) / log (K n)) atTop (𝓝 0) :=
    hlogA.div_atTop hlogK
  have logSmall : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hloglogK_ratio : Tendsto (fun n => log (log (K n)) / log (K n)) atTop (𝓝 0) :=
    logSmall.comp hlogK
  have hB : Tendsto (fun n : ℕ => log (log n) / log (K n)) atTop (𝓝 1) := by
    have hlimit : Tendsto
        (fun n => 1 + log (log (K n)) / log (K n) + log (A n) / log (K n))
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hloglogK_ratio).add hlogA_ratio
    apply hlimit.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 2]
      with n hn hk
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hk' : (1 : ℝ) < K n :=
      show (1 : ℝ) < (inverseFactorial n : ℝ) by
        exact_mod_cast (show 1 < inverseFactorial n by omega)
    have hlog := log_pos hk'
    have hKpos : 0 < K n := by linarith
    have ha : 0 < A n := div_pos (log_pos hn') (mul_pos hKpos hlog)
    have hprod : log (n : ℝ) = (K n * log (K n)) * A n := by
      unfold A
      field_simp
    rw [hprod, Real.log_mul (mul_ne_zero hKpos.ne' hlog.ne') ha.ne',
      Real.log_mul hKpos.ne' hlog.ne']
    field_simp
  have hfinal := hB.div hA (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [div_self (one_ne_zero : (1 : ℝ) ≠ 0)] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 2,
      tendsto_atTop.1 (tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)) 2]
    with n hn hk hln
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hk' : (1 : ℝ) < K n :=
      show (1 : ℝ) < (inverseFactorial n : ℝ) by
        exact_mod_cast (show 1 < inverseFactorial n by omega)
  have hlog := log_pos hk'
  have hKpos : 0 < K n := by linarith
  change (2 : ℝ) ≤ log (n : ℝ) at hln
  have hln' : 1 < log (n : ℝ) := by linarith
  change log (log n) / log (K n) / A n = K n / (log n / log (log n))
  unfold A
  field_simp [hlog.ne', hKpos.ne', (log_pos hn').ne', (log_pos hln').ne']

end EdgeOrderedDiamond



namespace EdgeOrderedDiamond

/-- Finite additive error in inverse-factorial scale gives the claimed leading constant. -/
theorem sharp_of_factorial_bracket (f : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, n * (inverseFactorial n - 12) ≤ f n ∧
                         f n ≤ n * (inverseFactorial n + 2)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) * (log n / log (log n)))) atTop (𝓝 1) := by
  let K (n : ℕ) : ℝ := inverseFactorial n
  let R (n : ℕ) : ℝ := (f n : ℝ) / ((n : ℝ) * K n)
  have hK : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop.comp inverseFactorial_tendsto
  have hlo : ∀ᶠ n in atTop, 1 - 12 / K n ≤ R n := by
    filter_upwards [h, eventually_gt_atTop (0 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 12]
      with n hf hn hk
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hk' : 0 < K n := by
      change (0 : ℝ) < (inverseFactorial n : ℝ)
      exact_mod_cast (show 0 < inverseFactorial n by omega)
    have hbound : (n : ℝ) * (K n - 12) ≤ f n := by
      have hh : ((n * (inverseFactorial n - 12) : ℕ) : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hf.1
      simpa only [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat, K] using hh
    unfold R
    rw [le_div_iff₀ (mul_pos hn' hk')]
    calc
      _ = (n : ℝ) * (K n - 12) := by field_simp
      _ ≤ _ := hbound
  have hhi : ∀ᶠ n in atTop, R n ≤ 1 + 2 / K n := by
    filter_upwards [h, eventually_gt_atTop (0 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 12]
      with n hf hn hk
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hk' : 0 < K n := by
      change (0 : ℝ) < (inverseFactorial n : ℝ)
      exact_mod_cast (show 0 < inverseFactorial n by omega)
    have hbound : (f n : ℝ) ≤ (n : ℝ) * (K n + 2) := by
      have hh : (f n : ℝ) ≤ ((n * (inverseFactorial n + 2) : ℕ) : ℝ) := by exact_mod_cast hf.2
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, K] using hh
    unfold R
    rw [div_le_iff₀ (mul_pos hn' hk')]
    calc
      _ ≤ (n : ℝ) * (K n + 2) := hbound
      _ = _ := by field_simp
  have hlo' : Tendsto (fun n => 1 - 12 / K n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (12 : ℝ))).div_atTop hK)
  have hhi' : Tendsto (fun n => 1 + 2 / K n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hK)
  have hR : Tendsto R atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo' hhi' hlo hhi
  have hmul := hR.mul inverse_factorial_log_asymptotic
  rw [mul_one] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ), tendsto_atTop.1 inverseFactorial_tendsto 12,
      tendsto_atTop.1 (tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)) 2]
    with n hn hk hlog
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hk' : 0 < K n := by
    change (0 : ℝ) < (inverseFactorial n : ℝ)
    exact_mod_cast (show 0 < inverseFactorial n by omega)
  change (2 : ℝ) ≤ log n at hlog
  have hlog' : 0 < log (log n) := log_pos (by linarith)
  change (f n : ℝ) / ((n : ℝ) * K n) * (K n / (log n / log (log n))) =
    (f n : ℝ) / ((n : ℝ) * (log n / log (log n)))
  field_simp [show (n : ℝ) ≠ 0 by linarith, hk'.ne', (log_pos hn').ne', hlog'.ne']

end EdgeOrderedDiamond


