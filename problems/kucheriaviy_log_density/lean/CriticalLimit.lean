module
public import problems.kucheriaviy_log_density.lean.MonotoneDensity
public import problems.kucheriaviy_log_density.lean.FiniteOptimizer
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

open Filter Finset
open scoped Topology

namespace Kucheriaviy

noncomputable def L (N : ℕ) : ℝ := Real.logb 2 (N:ℝ)

theorem L_floor (N : ℕ) : ⌊L N⌋₊=Nat.log 2 N := by
  simpa [L] using Real.natFloor_logb_natCast 2 N

theorem L_atTop : Tendsto L atTop atTop :=
  (Real.tendsto_logb_atTop (show (1:ℝ)<2 by norm_num)).comp tendsto_natCast_atTop_atTop

theorem dyadicIndex_atTop : Tendsto (Nat.log 2) atTop atTop := by
  have h := (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop).comp L_atTop
  apply h.congr
  intro N
  exact L_floor N

theorem dyadicIndex_ratio :
    Tendsto (fun N : ℕ => (Nat.log 2 N : ℝ) / L N) atTop (𝓝 1) := by
  have h := (tendsto_nat_floor_div_atTop : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)/x) atTop (𝓝 1)).comp L_atTop
  apply h.congr
  intro N
  change (⌊L N⌋₊ : ℝ)/L N = (Nat.log 2 N : ℝ)/L N
  rw [L_floor]

/-- A monotone sequence with dyadic quadratic-log growth has that growth at every index. -/
theorem dyadic_interpolation (O : ℕ→ℝ) (hmono : Monotone O) {c : ℝ}
    (hdy : Tendsto (fun k : ℕ => O (2^k)/(k:ℝ)^2) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => O N/(L N)^2) atTop (𝓝 c) := by
  have hkp : Tendsto (fun N : ℕ => Nat.log 2 N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) dyadicIndex_atTop
  have hi : Tendsto (fun N : ℕ => (L N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp L_atTop
  have hratio' : Tendsto (fun N : ℕ => ((Nat.log 2 N+1:ℕ):ℝ)/L N) atTop (𝓝 1) := by
    have hh := dyadicIndex_ratio.add hi
    simpa [Nat.cast_add,add_div,one_div] using hh
  have hlow := (hdy.comp dyadicIndex_atTop).mul (dyadicIndex_ratio.pow 2)
  have hhigh := (hdy.comp hkp).mul (hratio'.pow 2)
  have hlow' : Tendsto (fun N : ℕ => O (2^(Nat.log 2 N))/(L N)^2) atTop (𝓝 c) := by
    rw [show c=c*(1:ℝ)^2 by ring]
    apply hlow.congr'
    filter_upwards [
      dyadicIndex_atTop.eventually (eventually_gt_atTop (0:ℕ)),
      L_atTop.eventually (eventually_gt_atTop (0:ℝ))] with N hN hL
    have hN' : (Nat.log 2 N : ℝ)≠0 := by exact_mod_cast hN.ne'
    change O (2^(Nat.log 2 N))/(Nat.log 2 N : ℝ)^2 *
      ((Nat.log 2 N : ℝ)/L N)^2 = O (2^(Nat.log 2 N))/(L N)^2
    field_simp [hN',hL.ne']
  have hhigh' : Tendsto (fun N : ℕ => O (2^(Nat.log 2 N+1))/(L N)^2) atTop (𝓝 c) := by
    rw [show c=c*(1:ℝ)^2 by ring]
    apply hhigh.congr'
    filter_upwards [L_atTop.eventually (eventually_gt_atTop (0:ℝ))] with N hL
    have hN' : ((Nat.log 2 N+1:ℕ):ℝ)≠0 := by positivity
    change O (2^(Nat.log 2 N+1))/((Nat.log 2 N+1:ℕ):ℝ)^2 *
      (((Nat.log 2 N+1:ℕ):ℝ)/L N)^2 = O (2^(Nat.log 2 N+1))/(L N)^2
    field_simp [hN',hL.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' hhigh'
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact div_le_div_of_nonneg_right (hmono (Nat.pow_log_le_self 2 hN.ne')) (by positivity)
  · exact Eventually.of_forall (fun N =>
      div_le_div_of_nonneg_right (hmono (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le) (by positivity))

/-- The sole analytic input is the published Kucheriaviy 2026 Lemma 6.2,
expressed in base-2 logarithms: S₂(N)/(log₂N)^3 tends to some positive c.
No differentiating of asymptotic equivalents is assumed. -/
theorem odd_critical_asymptotic {c : ℝ} (hc : 0<c)
    (hS : Tendsto (fun N : ℕ => totalWeight 2 N/(L N)^3) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => oddWeightSum 2 N/(L N)^2) atTop (𝓝 (3*c)) := by
  let S (k : ℕ) := totalWeight 2 (2^k)
  let O (k : ℕ) := oddWeightSum 2 (2^k)
  have hstep : ∀ k, S (k+1)-S k=O (k+1) := by
    intro k
    have h := two_recurrence (2^(k+1))
    have hpow : (2:ℕ)^(k+1)/2=2^k := by simp [pow_succ]
    rw [hpow] at h
    exact h
  have hmono : Monotone O := by
    intro a b hab
    exact oddWeight_mono (by norm_num : (0:ℝ)≤2) (pow_le_pow_right₀ (by decide : (1:ℕ)≤2) hab)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hS' : Tendsto (fun k : ℕ => S k/(k:ℝ)^3) atTop (𝓝 c) := by
    have h := hS.comp hp
    apply h.congr
    intro k
    change totalWeight 2 (2^k)/(L (2^k))^3 = S k/(k:ℝ)^3
    simp [L,S,Nat.cast_pow,Real.logb_pow]
  exact dyadic_interpolation _ (oddWeight_mono (by norm_num : (0:ℝ)≤2))
    (monotone_density_cubic S O hc hstep hmono hS')

/-- Exact answer to §1.5: log₂(N) D₂(N) tends to 3, using the proven finite
maximizer and the sole published harmonic-sum premise. -/
theorem critical_density_limit {c : ℝ} (hc : 0<c)
    (hS : Tendsto (fun N : ℕ => totalWeight 2 N/(L N)^3) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => L N * density 2 (topInterval N) N) atTop (𝓝 3) := by
  have hO := odd_critical_asymptotic hc hS
  have h := hO.div hS hc.ne'
  rw [show 3*c/c=3 by field_simp [hc.ne']] at h
  apply h.congr'
  filter_upwards [
    L_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_order.1 hS).1 0 hc] with N hL hpos
  have hs : totalWeight 2 N ≠0 := by
    intro he
    simp [he] at hpos
  change (oddWeightSum 2 N/(L N)^2)/(totalWeight 2 N/(L N)^3) =
      L N * density 2 (topInterval N) N
  unfold density
  change _ = L N * ((∑ a∈topInterval N, weight 2 a)/totalWeight 2 N)
  rw [top_sum_eq_sub, two_recurrence]
  field_simp [hL.ne',hs]

/-- Natural-log form, with exactly the asymptotic hypothesis stated in
Kucheriaviy Lemma 6.2 (the positive coefficient there is C₂/3). -/
theorem critical_density_natural_log {c : ℝ} (hc : 0<c)
    (hS : Tendsto (fun N : ℕ => totalWeight 2 N/(Real.log (N:ℝ))^3) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => Real.log (N:ℝ)*density 2 (topInterval N) N) atTop
      (𝓝 (3*Real.log 2)) := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : 0 < (Real.log 2)^3*c := by positivity
  have hS' : Tendsto (fun N : ℕ => totalWeight 2 N/(L N)^3) atTop
      (𝓝 ((Real.log 2)^3*c)) := by
    apply (hS.const_mul ((Real.log 2)^3)).congr
    intro N
    change (Real.log 2)^3*(totalWeight 2 N/(Real.log (N:ℝ))^3) =
      totalWeight 2 N/(Real.logb 2 (N:ℝ))^3
    rw [Real.logb,div_pow,div_div_eq_mul_div]
    ring
  have h := (critical_density_limit hc' hS').const_mul (Real.log 2)
  rw [mul_comm (Real.log 2) 3] at h
  apply h.congr
  intro N
  change Real.log 2*(Real.logb 2 (N:ℝ)*density 2 (topInterval N) N) =
    Real.log (N:ℝ)*density 2 (topInterval N) N
  rw [Real.logb,← mul_assoc]
  field_simp [hh.ne']

end Kucheriaviy
