module
public import problems.kucheriaviy_log_density.lean.CriticalFinite
public import problems.kucheriaviy_log_density.lean.CriticalLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter Topology

/-- Natural logarithmic scale, and an integer approximation to it. -/
def logLogN (N : ℕ) : ℝ := Real.log (Real.log (N:ℝ))
def logLogFloor (N : ℕ) : ℕ := ⌊logLogN N⌋₊
def cutoffExponent (N : ℕ) : ℕ := dyad N / (logLogFloor N)^3
def dyadicSmallCutoff (N : ℕ) : ℕ := 2^(cutoffExponent N)

theorem logN_atTop : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logLogN_atTop : Tendsto logLogN atTop atTop :=
  Real.tendsto_log_atTop.comp logN_atTop

theorem logLogFloor_atTop : Tendsto logLogFloor atTop atTop :=
  tendsto_nat_floor_atTop.comp logLogN_atTop

theorem logLogFloor_ratio : Tendsto (fun N => (logLogFloor N:ℝ)/logLogN N) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp logLogN_atTop

theorem dyad_logN_ratio :
    Tendsto (fun N : ℕ => (dyad N:ℝ)/Real.log (N:ℝ)) atTop (𝓝 (1/Real.log 2)) := by
  have h := dyadicIndex_ratio.div_const (Real.log 2)
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 logN_atTop) 1] with N hN
  have hN0 : Real.log (N:ℝ) ≠ 0 := (zero_lt_one.trans_le hN).ne'
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change (dyad N:ℝ)/(Real.log (N:ℝ)/Real.log 2)/Real.log 2 =
    (dyad N:ℝ)/Real.log (N:ℝ)
  field_simp [hN0,h2]

theorem logLogFloor_four_le_dyad : ∀ᶠ N in atTop, (logLogFloor N)^4 ≤ dyad N := by
  have hsmall : Tendsto (fun N : ℕ => (logLogN N)^4/Real.log (N:ℝ)) atTop (𝓝 0) := by
    simpa [logLogN,Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp logN_atTop
  let c : ℝ := 1/(2*Real.log 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < 1/Real.log 2 := by
    dsimp [c]
    apply one_div_lt_one_div_of_lt
    · exact Real.log_pos (by norm_num)
    · linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hs : ∀ᶠ N in atTop, (logLogN N)^4/Real.log (N:ℝ) < c :=
    (tendsto_order.1 hsmall).2 c hc
  have hd : ∀ᶠ N in atTop, c < (dyad N:ℝ)/Real.log (N:ℝ) :=
    (tendsto_order.1 dyad_logN_ratio).1 c hc'
  filter_upwards [hs,hd,(tendsto_atTop.1 logN_atTop) 1,(tendsto_atTop.1 logLogN_atTop) 1] with N hsN hdN hN hTN
  have hnp : 0 < Real.log (N:ℝ) := zero_lt_one.trans_le hN
  have hle : (logLogN N)^4 ≤ dyad N :=
    (div_le_div_iff_of_pos_right hnp).1 (hsN.le.trans hdN.le)
  have ht : (logLogFloor N:ℝ) ≤ logLogN N := Nat.floor_le (zero_lt_one.trans_le hTN).le
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 4).trans hle

theorem cutoffExponent_ge_floor :
    ∀ᶠ N in atTop, logLogFloor N ≤ cutoffExponent N := by
  filter_upwards [logLogFloor_four_le_dyad,(tendsto_atTop.1 logLogFloor_atTop) 1] with N h4 ht
  change logLogFloor N ≤ dyad N / (logLogFloor N)^3
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  simpa [pow_succ,mul_comm] using h4

theorem cutoffExponent_atTop : Tendsto cutoffExponent atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [cutoffExponent_ge_floor,(tendsto_atTop.1 logLogFloor_atTop) A] with N hN hA
  exact hA.trans hN

theorem dyadicSmallCutoff_atTop : Tendsto dyadicSmallCutoff atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp cutoffExponent_atTop

theorem log_dyad_ratio :
    Tendsto (fun N : ℕ => Real.log (dyad N:ℝ)/logLogN N) atTop (𝓝 1) := by
  have hc : 0 < 1/Real.log 2 := by positivity
  have hlog := Real.continuousAt_log hc.ne' |>.tendsto.comp dyad_logN_ratio
  have hdiv : Tendsto (fun N => Real.log ((dyad N:ℝ)/Real.log (N:ℝ)) / logLogN N)
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog.mul (tendsto_inv_atTop_zero.comp logLogN_atTop)
  have h := hdiv.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 dyadicIndex_atTop) 1,(tendsto_atTop.1 logN_atTop) 1,
    (tendsto_atTop.1 logLogN_atTop) 1] with N hd hN hT
  have hd0 : (dyad N:ℝ) ≠ 0 := by
    exact_mod_cast (show dyad N ≠ 0 by change Nat.log 2 N ≠ 0; omega)
  have hN0 := (zero_lt_one.trans_le hN).ne'
  have hT0 := (zero_lt_one.trans_le hT).ne'
  rw [Real.log_div hd0 hN0]
  change (Real.log (dyad N:ℝ)-logLogN N)/logLogN N+1 = _
  field_simp [hT0]
  ring

theorem log_floor_ratio_zero :
    Tendsto (fun N : ℕ => Real.log (logLogFloor N:ℝ)/logLogN N) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun N : ℕ => Real.log (logLogN N)/logLogN N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp logLogN_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
  · filter_upwards [(tendsto_atTop.1 logLogFloor_atTop) 1,
      (tendsto_atTop.1 logLogN_atTop) 1] with N hF hT
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hF)) (zero_lt_one.trans_le hT).le
  · filter_upwards [(tendsto_atTop.1 logLogFloor_atTop) 1,
      (tendsto_atTop.1 logLogN_atTop) 1] with N hF hT
    have hTp : 0 < logLogN N := zero_lt_one.trans_le hT
    have hFp : 0 < (logLogFloor N:ℝ) := by positivity
    gcongr
    exact Nat.floor_le hTp.le

theorem log_cutoffExponent_bounds :
    ∀ᶠ N in atTop,
      Real.log (dyad N:ℝ) - 3*Real.log (logLogFloor N:ℝ) - Real.log 2 ≤
        Real.log (cutoffExponent N:ℝ) ∧
      Real.log (cutoffExponent N:ℝ) ≤ Real.log (dyad N:ℝ) - 3*Real.log (logLogFloor N:ℝ) := by
  filter_upwards [cutoffExponent_ge_floor,(tendsto_atTop.1 logLogFloor_atTop) 1,
    (tendsto_atTop.1 dyadicIndex_atTop) 1] with N hs ht hd
  let t := logLogFloor N
  let D := dyad N
  let j := cutoffExponent N
  have ht0 : 0 < t := by omega
  have hd0 : 0 < D := by
    change 0 < Nat.log 2 N
    omega
  have hj0 : 0 < j := by omega
  have hj : j = D/t^3 := rfl
  have hupper : (j:ℝ) ≤ (D:ℝ)/(t:ℝ)^3 := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast (show j*t^3 ≤ D by rw [hj]; exact Nat.div_mul_le_self _ _)
  have hlower : (D:ℝ)/(t:ℝ)^3 ≤ 2*(j:ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    have hh : D < (j+1)*t^3 := (Nat.div_lt_iff_lt_mul (by positivity)).1 (by rw [← hj]; omega)
    exact_mod_cast (le_trans hh.le (Nat.mul_le_mul_right _ (show j+1≤2*j by omega)))
  have htR : 0 < (t:ℝ) := by positivity
  have hjR : 0 < (j:ℝ) := by positivity
  have hdR : 0 < (D:ℝ) := by positivity
  have hloghi := Real.log_le_log hjR hupper
  rw [Real.log_div hdR.ne' (pow_ne_zero _ htR.ne'),Real.log_pow] at hloghi
  have hloglo := Real.log_le_log (div_pos hdR (by positivity)) hlower
  rw [Real.log_div hdR.ne' (pow_ne_zero _ htR.ne'),Real.log_pow,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hjR.ne'] at hloglo
  change Real.log (D:ℝ) - 3*Real.log (t:ℝ) - Real.log 2 ≤ Real.log (j:ℝ) ∧
    Real.log (j:ℝ) ≤ Real.log (D:ℝ) - 3*Real.log (t:ℝ)
  norm_num at hloghi hloglo
  exact ⟨by linarith, by linarith⟩

theorem log_cutoffExponent_ratio :
    Tendsto (fun N : ℕ => Real.log (cutoffExponent N:ℝ)/logLogN N) atTop (𝓝 1) := by
  have htop : Tendsto (fun N : ℕ => (Real.log (dyad N:ℝ)-3*Real.log (logLogFloor N:ℝ))/logLogN N) atTop (𝓝 1) := by
    have h := log_dyad_ratio.sub (log_floor_ratio_zero.const_mul 3)
    simpa [sub_div,mul_div_assoc] using h
  have hbot : Tendsto (fun N : ℕ => (Real.log (dyad N:ℝ)-3*Real.log (logLogFloor N:ℝ)-Real.log 2)/logLogN N) atTop (𝓝 1) := by
    have hz : Tendsto (fun N => Real.log 2 / logLogN N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp logLogN_atTop).const_mul (Real.log 2)
    simpa [sub_div] using htop.sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop
  · filter_upwards [log_cutoffExponent_bounds,(tendsto_atTop.1 logLogN_atTop) 1] with N hN hT
    exact div_le_div_of_nonneg_right hN.1 (zero_lt_one.trans_le hT).le
  · filter_upwards [log_cutoffExponent_bounds,(tendsto_atTop.1 logLogN_atTop) 1] with N hN hT
    exact div_le_div_of_nonneg_right hN.2 (zero_lt_one.trans_le hT).le

theorem logLog_cutoff_ratio :
    Tendsto (fun N : ℕ => Real.log (Real.log (dyadicSmallCutoff N:ℝ))/logLogN N) atTop (𝓝 1) := by
  have hz : Tendsto (fun N => Real.log (Real.log 2) / logLogN N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp logLogN_atTop).const_mul (Real.log (Real.log 2))
  have h := log_cutoffExponent_ratio.add hz
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 cutoffExponent_atTop) 1] with N hN
  have hj : 0 < (cutoffExponent N:ℝ) := by positivity
  unfold dyadicSmallCutoff
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_mul hj.ne' (Real.log_pos (by norm_num)).ne']
  ring

end
end Kucheriaviy
