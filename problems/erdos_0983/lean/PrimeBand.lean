module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Tactic

@[expose] public section

namespace Erdos983Intermediate.Param
open Filter Asymptotics
open scoped Topology

/-- Uniform two-sided estimates with fixed relative error, proved from the
Mathlib prime number theorem. -/
theorem pnt_tenth_bounds : ∀ᶠ n : ℕ in atTop,
    (9/10:ℝ)*n ≤ (n.primeCounting:ℝ)*Real.log n ∧
    (n.primeCounting:ℝ)*Real.log n ≤ (11/10:ℝ)*n := by
  have he := Nat.isEquivalent_primeCounting.isLittleO.bound (c := (1/10:ℝ)) (by norm_num)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually he, eventually_gt_atTop (1:ℕ)] with n hn hn1
  have hnR : (1:ℝ) < n := by exact_mod_cast hn1
  have hl := Real.log_pos hnR
  simp only [Pi.sub_apply,Real.norm_eq_abs,Nat.floor_natCast] at hn
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/Real.log n), abs_le] at hn
  constructor
  · apply (div_le_iff₀ hl).mp
    calc
      _ = (n:ℝ)/Real.log n - (1/10:ℝ)*((n:ℝ)/Real.log n) := by ring
      _ ≤ _ := by linarith [hn.1]
  · apply (le_div_iff₀ hl).mp
    calc
      _ ≤ (n:ℝ)/Real.log n + (1/10:ℝ)*((n:ℝ)/Real.log n) := by linarith [hn.2]
      _ = _ := by ring

/-- Dyadic prime bands contain at least a constant times the square root
of their lower endpoint. Counts use the strict-upper-bound convention. -/
theorem prime_band_from_PNT : ∃ c : ℝ, 0<c ∧ ∀ᶠ P:ℕ in atTop,
    c*Real.sqrt (P:ℝ) ≤ ((Nat.primeCounting' (2*P)-Nat.primeCounting' P:ℕ):ℝ) := by
  refine ⟨1/10,by norm_num,?_⟩
  have hc : Tendsto (fun p:ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun p:ℕ => 2*p-1) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro N
    filter_upwards [eventually_ge_atTop (max N 1)] with p hp
    omega
  have hl : Tendsto (fun p:ℕ => Real.log (p:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hc
  filter_upwards [pnt_tenth_bounds,hk.eventually pnt_tenth_bounds,
    hl.eventually_ge_atTop 4,eventually_ge_atTop (20:ℕ)] with p hp hq hlog hp20
  have hpR : (20:ℝ) ≤ p := by exact_mod_cast hp20
  have hpos : (0:ℝ) < p := by linarith
  have hlpos : 0 < Real.log (p:ℝ) := by linarith
  let k := 2*p-1
  have hkR : (k:ℝ) = 2*(p:ℝ)-1 := by
    dsimp [k]
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  have hkpos : (0:ℝ)<k := by linarith
  have hlogk : Real.log (k:ℝ) ≤ (5/4:ℝ)*Real.log p := by
    calc
      _ ≤ Real.log (2*(p:ℝ)) := Real.log_le_log hkpos (by linarith)
      _ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hpos.ne'
      _ ≤ _ := by
        have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
        linarith
  change (9/10:ℝ)*k ≤ (k.primeCounting:ℝ)*Real.log k ∧ _ at hq
  have hqprod : (9/10:ℝ)*k ≤ (k.primeCounting:ℝ)*((5/4:ℝ)*Real.log p) :=
    hq.1.trans (mul_le_mul_of_nonneg_left hlogk (by positivity))
  have hupper : (p.primeCounting':ℝ)*Real.log p ≤ (11/10:ℝ)*p := by
    apply le_trans _ hp.2
    apply mul_le_mul_of_nonneg_right _ hlpos.le
    exact_mod_cast Nat.monotone_primeCounting' (show p≤p+1 by omega)
  have hcast : k.primeCounting = (2*p).primeCounting' := Nat.primeCounting_sub_one _
  have hnle : p.primeCounting' ≤ (2*p).primeCounting' :=
    Nat.monotone_primeCounting' (by omega)
  have hd : (((2*p).primeCounting' - p.primeCounting' : ℕ):ℝ) * Real.log p ≥ (1/5:ℝ)*p := by
    rw [Nat.cast_sub hnle, ← hcast]
    rw [hkR] at hqprod
    nlinarith
  have hsqrtlog : Real.log (p:ℝ) ≤ 2*Real.sqrt p := by
    have H := Real.log_le_rpow_div hpos.le (show 0<(1/2:ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at H
    linarith
  have hspos : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.2 hpos
  have hmul := mul_le_mul_of_nonneg_left hsqrtlog (show 0≤(((2*p).primeCounting' - p.primeCounting':ℕ):ℝ) by positivity)
  have H : (1/10:ℝ)*Real.sqrt p * Real.sqrt p ≤
      (((2*p).primeCounting' - p.primeCounting':ℕ):ℝ)*Real.sqrt p := by
    nlinarith [Real.sq_sqrt hpos.le]
  exact le_of_mul_le_mul_right H hspos

/-- Any fixed multiple of log log n is eventually less than the prime count. -/
theorem prime_counting_loglog_lower (Q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Q*Real.log (Real.log n) ≤ (n.primeCounting:ℝ) := by
  let C := max Q 0
  have hC : 0 ≤ C := le_max_right _ _
  have hQC : Q ≤ C := le_max_left _ _
  have hc : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).comp hc
  have hl := Real.tendsto_log_atTop.comp hc
  filter_upwards [pnt_tenth_bounds,ht.eventually_ge_atTop (32*(C+1)),
    hl.eventually_ge_atTop 1,eventually_gt_atTop (1:ℕ)] with n hp hnlarge hlog hn1
  have hnR : (1:ℝ)<n := by exact_mod_cast hn1
  have hnpos : (0:ℝ)<n := by linarith
  change 1 ≤ Real.log (n:ℝ) at hlog
  have hlpos : 0 < Real.log (n:ℝ) := by linarith
  let t := (n:ℝ)^(1/4:ℝ)
  have htpos : 0<t := Real.rpow_pos_of_pos hnpos _
  have htt : t^4 = n := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hnpos.le]
    norm_num
  have hlogbound : Real.log (n:ℝ) ≤ 4*t := by
    have H := Real.log_le_rpow_div hnpos.le (show 0<(1/4:ℝ) by norm_num)
    change Real.log (n:ℝ) ≤ t / (1/4:ℝ) at H
    linarith
  have hloglog_nonneg : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlog
  have hloglog : Real.log (Real.log n) ≤ Real.log n := by
    linarith [Real.log_le_sub_one_of_pos hlpos]
  have h1 : Q*Real.log (Real.log n) ≤ 4*C*t :=
    calc
      _ ≤ C*Real.log (Real.log n) := mul_le_mul_of_nonneg_right hQC hloglog_nonneg
      _ ≤ C*Real.log n := mul_le_mul_of_nonneg_left hloglog hC
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hlogbound hC
        linarith
  have h2 : (4*C*t)*Real.log n ≤ (9/10:ℝ)*n := by
    have H := mul_le_mul_of_nonneg_left hlogbound (show 0≤4*C*t by positivity)
    have hlarge : 32*(C+1) ≤ t := hnlarge
    have hsmall : 16*C ≤ (9/10:ℝ)*t^2 := by
      have htl : 32 ≤ t := by linarith
      nlinarith [mul_nonneg (show 0≤t-32 by linarith) htpos.le]
    have HH := mul_le_mul_of_nonneg_right hsmall (show 0≤t^2 by positivity)
    nlinarith [htt]
  exact h1.trans (le_of_mul_le_mul_right (h2.trans hp.1) hlpos)

/-- The prime counting function has density zero. -/
theorem prime_counting_density_zero :
    Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hc : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hc
  have H : Tendsto (fun n:ℕ => (11/10:ℝ)*(Real.log (n:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hl.inv_tendsto_atTop.const_mul (11/10:ℝ)
  apply squeeze_zero' _ _ H
  · exact Filter.Eventually.of_forall (fun n => by positivity)
  · filter_upwards [pnt_tenth_bounds,eventually_gt_atTop (1:ℕ)] with n hn hn1
    have hnR : (1:ℝ)<n := by exact_mod_cast hn1
    have hpos : (0:ℝ)<n := by linarith
    have hlpos := Real.log_pos hnR
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hpos hlpos).mpr
    exact hn.2

end Erdos983Intermediate.Param
