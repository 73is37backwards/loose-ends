module
public import problems.kucheriaviy_log_density.lean.RoughRankLimit
public import problems.kucheriaviy_log_density.lean.SubcriticalCutoff

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter Finset
open scoped Topology

theorem logLogFloor_good : ∀ᶠ N in atTop, 1≤logLogFloor N ∧ (logLogFloor N:ℝ)≤logLogN N := by
  filter_upwards [logLogFloor_atTop.eventually_ge_atTop 1,logLogN_atTop.eventually_ge_atTop 1] with N hf hT
  exact ⟨hf,Nat.floor_le (zero_lt_one.trans_le hT).le⟩

theorem logLogFloor_sq_dominate (C : ℝ) :
    ∀ᶠ N in atTop, C*logLogN N ≤ (logLogFloor N:ℝ)^2 := by
  filter_upwards [logLogN_atTop.eventually_ge_atTop 1,
    logLogFloor_atTop.eventually_ge_atTop (⌈max 4 (2*|C|)⌉₊)] with N hT hF
  let t : ℝ := logLogFloor N
  have ht : max 4 (2*|C|)≤t := (Nat.le_ceil _).trans (by dsimp [t]; exact_mod_cast hF)
  have ht4 : 4≤t := (le_max_left _ _).trans ht
  have htC : 2*|C|≤t := (le_max_right _ _).trans ht
  have hTF : logLogN N < t+1 := Nat.lt_floor_add_one _
  have hTF' : logLogN N ≤ 2*t := by linarith
  calc
    C*logLogN N ≤ |C| * logLogN N := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |C| * (2*t) := mul_le_mul_of_nonneg_left hTF' (abs_nonneg _)
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0≤t by linarith) (sub_nonneg.mpr htC)]

def logLogRoughMoment (z : ℕ→ℝ) (N : ℕ) : ℝ := roughMomentCoefficient (z N) (logLogFloor N)
def logLogSigma (z : ℕ→ℝ) (N : ℕ) : ℝ := Real.sqrt (z N*logLogN N)
def logLogRoughRankCutoff (z : ℕ→ℝ) (N : ℕ) : ℕ :=
  roughRankCutoff (logLogRoughMoment z N) (logLogSigma z N)

theorem logLogRoughRankCutoff_limits (z : ℕ→ℝ) (hz : ∀ᶠ n in atTop, 0<z n ∧ z n≤5/2) :
    Tendsto (fun n=>(logLogRoughRankCutoff z n:ℝ)/logLogSigma z n) atTop (𝓝 0) ∧
      Tendsto (fun n=>logLogRoughMoment z n/((logLogRoughRankCutoff z n:ℝ)+1)) atTop (𝓝 0) := by
  apply roughRankCutoff_limits
  · filter_upwards [hz,logLogFloor_good,logLogN_atTop.eventually_ge_atTop 1] with n hzn hn hT
    exact ⟨roughMomentCoefficient_nonneg hzn.1.le hn.1,Real.sqrt_pos.mpr (mul_pos hzn.1 (by linarith))⟩
  · exact roughMomentCoefficient_div_sigma_limit _ _ _ logLogFloor_good logLogN_atTop hz

theorem logLogRoughRankCutoff_le_sq (z : ℕ→ℝ) (hz : ∀ᶠ n in atTop, 0<z n ∧ z n≤5/2) :
    ∀ᶠ n in atTop, logLogRoughRankCutoff z n≤(logLogFloor n)^2 := by
  have hSmall := (tendsto_order.1 (logLogRoughRankCutoff_limits z hz).1).2 1 zero_lt_one
  filter_upwards [hSmall,hz,logLogN_atTop.eventually_ge_atTop 3,logLogFloor_sq_dominate 1] with n hS hzn hT hDom
  have hσ : 0<logLogSigma z n := Real.sqrt_pos.mpr (mul_pos hzn.1 (by linarith))
  have hLe : (logLogRoughRankCutoff z n:ℝ)≤logLogSigma z n := by
    simpa using (div_le_iff₀ hσ).mp hS.le
  have hσLe : logLogSigma z n≤logLogN n := by
    unfold logLogSigma
    apply Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
    nlinarith only [mul_nonneg (show 0≤logLogN n by linarith) (show 0≤logLogN n-z n by linarith [hzn.2])]
  have hFin : (logLogRoughRankCutoff z n:ℝ)≤(logLogFloor n:ℝ)^2 := hLe.trans (hσLe.trans (by simpa using hDom))
  exact_mod_cast hFin

theorem logLogRoughMoment_bounded_limit (z : ℕ→ℝ) (B : ℝ)
    (hz : ∀ᶠ n in atTop, 0≤z n ∧ z n*logLogN n≤B) :
    Tendsto (logLogRoughMoment z) atTop (𝓝 0) :=
  roughMomentCoefficient_bounded_limit _ _ _ B logLogFloor_good logLogN_atTop hz

theorem roughGoodSetCutoff_zero (Y M : ℕ) (hM : 1≤M) :
    roughGoodSetCutoff Y M 0 = {1} := by
  classical
  ext b
  simp only [roughGoodSetCutoff,mem_filter,mem_singleton,Nat.le_zero]
  constructor
  · rintro ⟨hb,hO⟩
    have hpos := (mem_roughSetCutoff Y M b).mp hb |>.1
    have hnil : b.primeFactorsList=[] := List.length_eq_zero_iff.mp hO
    exact ((Nat.primeFactorsList_eq_nil b).mp hnil).resolve_left hpos.ne'
  · rintro rfl
    exact ⟨(mem_roughSetCutoff Y M 1).2 ⟨by decide,hM,fun p hp hd=>False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩,
      by simp [Omega]⟩

theorem roughGoodMass_zero (z : ℝ) (Y M : ℕ) (hM : 1≤M) :
    roughGoodMass z Y M 0=1 := by
  rw [roughGoodMass,roughGoodSetCutoff_zero Y M hM]
  simp [weight,Omega]

end
end Kucheriaviy
