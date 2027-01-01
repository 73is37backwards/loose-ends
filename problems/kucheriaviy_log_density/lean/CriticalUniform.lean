module
public import problems.kucheriaviy_log_density.lean.CriticalEulerTail
public import problems.kucheriaviy_log_density.lean.CriticalLimit
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace Kucheriaviy
noncomputable section
open Filter Finset
open scoped Topology

def rankCut (N : ℕ) : ℕ := Nat.sqrt (dyad N)

def criticalScale (z : ℕ → ℝ) (N : ℕ) : ℝ := (dyad N:ℝ)*Real.log (z N/2)

theorem dyad_atTop : Tendsto dyad atTop atTop := dyadicIndex_atTop

theorem dyad_cast_atTop : Tendsto (fun N : ℕ => (dyad N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp dyad_atTop

theorem rankCut_atTop : Tendsto rankCut atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [dyad_atTop.eventually (eventually_ge_atTop (k^2))] with N hN
  exact Nat.le_sqrt'.2 hN

theorem rankCut_ratio_zero : Tendsto (fun N : ℕ => (rankCut N:ℝ)/(dyad N:ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun N : ℕ => (rankCut N:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp rankCut_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall (fun N => by positivity)
  · filter_upwards [rankCut_atTop.eventually (eventually_gt_atTop (0:ℕ)),dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hk hK
    rw [←one_div]
    apply (div_le_div_iff₀ (by exact_mod_cast hK) (by exact_mod_cast hk)).2
    exact_mod_cast (show rankCut N*rankCut N≤1*dyad N by simpa [rankCut] using Nat.sqrt_le (dyad N))

theorem odd2_asymptotic_dyad {c : ℝ} (hc : 0<c)
    (hS : Tendsto (fun N : ℕ => totalWeight 2 N/(L N)^3) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => oddWeightSum 2 N/(dyad N:ℝ)^2) atTop (𝓝 (3*c)) := by
  have hO := odd_critical_asymptotic hc hS
  have hr := dyadicIndex_ratio
  have h := hO.div (hr.pow 2) (by norm_num : (1:ℝ)^2≠0)
  simp only [one_pow,div_one] at h
  apply h.congr'
  filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ)),L_atTop.eventually (eventually_gt_atTop (0:ℝ))] with N hK hL
  change (oddWeightSum 2 N/(L N)^2)/((dyad N:ℝ)/L N)^2 = _
  field_simp [hL.ne',show (dyad N:ℝ)≠0 by exact_mod_cast hK.ne']

theorem critical_z_tends_two {z : ℕ → ℝ} {a : ℝ} (hz : ∀ N,0<z N)
    (ha : Tendsto (criticalScale z) atTop (𝓝 a)) : Tendsto z atTop (𝓝 2) := by
  have h := tendsto_inv_atTop_zero.comp dyad_cast_atTop
  have hlog := ha.mul h
  simp only [mul_zero] at hlog
  have hlog' : Tendsto (fun N=>Real.log (z N/2)) atTop (𝓝 0) := by
    apply hlog.congr'
    filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hN
    change criticalScale z N * (dyad N:ℝ)⁻¹ = _
    unfold criticalScale
    field_simp [show (dyad N:ℝ)≠0 by exact_mod_cast hN.ne']
  have he := (Real.continuous_exp.tendsto 0).comp hlog'
  have he' : Tendsto (fun N=>Real.exp (Real.log (z N/2))) atTop (𝓝 1) := by simpa [Function.comp_def] using he
  have hh : Tendsto (fun N=>z N/2) atTop (𝓝 1) := he'.congr' (Eventually.of_forall (fun N=>Real.exp_log (by linarith [hz N])))
  have hfinal := hh.const_mul 2
  simpa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),mul_comm] using hfinal

theorem critical_rank_power {z : ℕ → ℝ} {a : ℝ} (hz : ∀ N,0<z N)
    (ha : Tendsto (criticalScale z) atTop (𝓝 a)) :
    Tendsto (fun N=>(z N/2)^rankCut N) atTop (𝓝 1) := by
  have h := ha.mul rankCut_ratio_zero
  rw [mul_zero] at h
  have he := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at he
  apply he.congr'
  filter_upwards [dyad_atTop.eventually (eventually_gt_atTop (0:ℕ))] with N hN
  change Real.exp (criticalScale z N*((rankCut N:ℝ)/(dyad N:ℝ))) = _
  have hbase : 0<z N/2 := by linarith [hz N]
  rw [show criticalScale z N*((rankCut N:ℝ)/(dyad N:ℝ))=((rankCut N:ℝ)*Real.log (z N/2)) by
    unfold criticalScale; field_simp [show (dyad N:ℝ)≠0 by exact_mod_cast hN.ne']]
  rw [Real.exp_nat_mul,Real.exp_log hbase]

theorem weight_ratio_two (z : ℝ) (n : ℕ) : weight z n=(z/2)^Omega n*weight 2 n := by
  unfold weight
  rw [div_pow,←mul_div_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^Omega n≠0)]

theorem abs_power_one_bound {r : ℝ} (hr : 0≤r) {m k : ℕ} (hm : m≤k) : |r^m-1|≤|r^k-1| := by
  by_cases h : 1≤r
  · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h)),abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h))]
    linarith [pow_le_pow_right₀ h hm]
  · have h1 : r≤1 := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hr h1)),abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hr h1))]
    have he : k=m+(k-m) := by omega
    have hh : r^k≤r^m := by rw [he,pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr h1)
    linarith

theorem odd_tilt_finite {z : ℝ} (hz : 0≤z) (hzq : z≤9/4) {X N k : ℕ} (hXN : X≤N) :
    |oddWeightSum z X-oddWeightSum 2 X|≤ |(z/2)^k-1| *oddWeightSum 2 N+2*(9/10:ℝ)^k*oddWeightSum (5/2) N := by
  classical
  let G := goodOdds X k
  let B := badOdds X k
  have hgood : |(∑ m∈G,weight z m)-(∑ m∈G,weight 2 m)| ≤ |(z/2)^k-1| *oddWeightSum 2 N := by
    rw [←sum_sub_distrib]
    calc
      _≤∑ m∈G,|weight z m-weight 2 m| := abs_sum_le_sum_abs _ _
      _≤∑ m∈G,|(z/2)^k-1| *weight 2 m := by
        apply sum_le_sum
        intro m hm
        have hk := (goodOdds_mem.mp hm).2.2
        rw [weight_ratio_two z m,←sub_one_mul,abs_mul,abs_of_nonneg (weight_nonneg (by norm_num) m)]
        exact mul_le_mul_of_nonneg_right (abs_power_one_bound (by linarith) hk) (weight_nonneg (by norm_num) m)
      _≤_ := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _=>weight_nonneg (by norm_num) m)
        intro m hm
        obtain ⟨⟨h1,hX⟩,ho,hk⟩ := goodOdds_mem.mp hm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hX.trans hXN⟩,ho⟩
  have hbz := bad_tail_bound (z:=z) (z':=5/2) (q:=9/10) hz (by norm_num) (by norm_num) (by norm_num) (by linarith : z/(5/2:ℝ)≤9/10) X k
  have hb2 := bad_tail_bound (z:=2) (z':=5/2) (q:=9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) X k
  have hbmono := oddWeight_mono (by norm_num : (0:ℝ)≤5/2) hXN
  have hb : |(∑ m∈B,weight z m)-(∑ m∈B,weight 2 m)| ≤ 2*(9/10:ℝ)^k*oddWeightSum (5/2) N := by
    have hnz : 0≤∑ m∈B,weight z m := sum_nonneg (fun _ _=>weight_nonneg hz _)
    have hn2 : 0≤∑ m∈B,weight 2 m := sum_nonneg (fun _ _=>weight_nonneg (by norm_num) _)
    have hmul := mul_le_mul_of_nonneg_left hbmono (show 0≤(9/10:ℝ)^k by positivity)
    apply abs_le.mpr
    constructor <;> linarith [hbz,hb2]
  have hez := good_bad_sum z X k
  have he2 := good_bad_sum 2 X k
  change (∑ m∈G,weight z m)+(∑ m∈B,weight z m)=_ at hez
  change (∑ m∈G,weight 2 m)+(∑ m∈B,weight 2 m)=_ at he2
  rw [←hez,←he2]
  calc
    _ = |((∑ m∈G,weight z m)-(∑ m∈G,weight 2 m))+((∑ m∈B,weight z m)-(∑ m∈B,weight 2 m))| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hgood hb)

theorem rank_tail_zero (C : ℝ) (hC : 0≤C) :
    Tendsto (fun N : ℕ => (9/10:ℝ)^rankCut N*(C*((dyad N:ℝ)+1)^3)/(dyad N:ℝ)^2) atTop (𝓝 0) := by
  have hpoly := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0:ℝ)≤9/10 by norm_num) (by norm_num)).comp rankCut_atTop
  have hbound := hpoly.const_mul (32*C)
  simp only [mul_zero] at hbound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall (fun N=>by positivity)
  · filter_upwards [dyad_atTop.eventually (eventually_ge_atTop (1:ℕ)),rankCut_atTop.eventually (eventually_ge_atTop (1:ℕ))] with N hK hk
    have hK0 : 0<(dyad N:ℝ) := by exact_mod_cast (show 0<dyad N by omega)
    have hk1 : 1≤(rankCut N:ℝ) := by exact_mod_cast hk
    have hK1 : 1≤(dyad N:ℝ) := by exact_mod_cast hK
    have hKsq : (dyad N:ℝ)+1≤((rankCut N:ℝ)+1)^2 := by
      have h := Nat.lt_succ_sqrt' (dyad N)
      exact_mod_cast (show dyad N+1≤(rankCut N+1)^2 by exact h)
    have hKsq' : (dyad N:ℝ)≤4*(rankCut N:ℝ)^2 := by nlinarith only [hKsq,hk1]
    have hpow : ((dyad N:ℝ)+1)^3≤8*(dyad N:ℝ)^3 := by
      have hh := pow_le_pow_left₀ (show 0≤(dyad N:ℝ)+1 by positivity) (show (dyad N:ℝ)+1≤2*(dyad N:ℝ) by linarith) 3
      nlinarith only [hh]
    have hdiv : ((dyad N:ℝ)+1)^3/(dyad N:ℝ)^2≤32*(rankCut N:ℝ)^2 := by
      apply (div_le_iff₀ (by positivity)).2
      calc
        _≤8*(dyad N:ℝ)^3 := hpow
        _=(8*(dyad N:ℝ))*(dyad N:ℝ)^2 := by ring
        _≤_ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    change (9/10:ℝ)^rankCut N*(C*((dyad N:ℝ)+1)^3)/(dyad N:ℝ)^2 ≤ _
    calc
      _=C*(9/10:ℝ)^rankCut N*(((dyad N:ℝ)+1)^3/(dyad N:ℝ)^2) := by ring
      _≤C*(9/10:ℝ)^rankCut N*(32*(rankCut N:ℝ)^2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _=_ := by simp only [Function.comp_apply]; ring

end
end Kucheriaviy
