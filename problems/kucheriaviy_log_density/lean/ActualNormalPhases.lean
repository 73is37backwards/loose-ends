module
public import problems.kucheriaviy_log_density.lean.PrimeRankParameters
public import problems.kucheriaviy_log_density.lean.NormalPhase
public import problems.kucheriaviy_log_density.lean.MovingSubcriticalCore
public import problems.kucheriaviy_log_density.lean.RoughRankChoice

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter Topology WeightedSperner

def subcriticalR (z : ℕ → ℝ) (N : ℕ) : ℝ := z N/2
def subcriticalRankLaw (z : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  normalizedRank (subcriticalQ z N)
def subcriticalEta (z : ℕ → ℝ) (N : ℕ) : ℝ :=
  (logLogRoughRankCutoff z N:ℝ)/subcriticalSigma z N

theorem subcriticalRank_full_conv (z : ℕ → ℝ) (hz : ∀ N, 0 < z N)
    (hz2 : ∀ N, z N < 2) (N k : ℕ) :
    normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (logLogFloor N)))) k =
      conv (subcriticalRankLaw z N) (geomPMF (subcriticalR z N)) k := by
  let Y := dyadicSmallCutoff N
  have he : dyadCutY N (logLogFloor N) = Y := rfl
  rw [he,normalizedRank_cons _ (fun i => (allPrimeRatio_bounds (hz N) (hz2 N) Y i).2)]
  have htail : Fin.tail (selectedRatio (z N) (allPrimeAt Y)) = subcriticalQ z N := by
    funext i
    rfl
  rw [htail]
  rfl

theorem subcriticalMean_le_fourT (rs : RosserSchoenfeldBounds) (z : ℕ → ℝ)
    (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N < 2) :
    ∀ᶠ N in atTop, subcriticalMean z N ≤ 4*logLogN N := by
  have hratio := (tendsto_order.1 (subcriticalMean_ratio rs z
    (Eventually.of_forall hz))).2 2 (by norm_num)
  filter_upwards [hratio,(tendsto_atTop.1 logLogN_atTop) 1] with N hN hT
  have hTp : 0 < logLogN N := zero_lt_one.trans_le hT
  have h := (div_lt_iff₀ (mul_pos (hz N) hTp)).1 hN
  have hzN := (hz2 N).le
  nlinarith [mul_le_mul_of_nonneg_right hzN hTp.le]

theorem subcriticalMean_over_sigma_atTop (rs : RosserSchoenfeldBounds) (z : ℕ → ℝ)
    (hz : ∀ N, 0 < z N)
    (hZT : Tendsto (fun N => z N*logLogN N) atTop atTop) :
    Tendsto (fun N => subcriticalMean z N/subcriticalSigma z N) atTop atTop := by
  have hratio := (tendsto_order.1 (subcriticalMean_ratio rs z
    (Eventually.of_forall hz))).1 (1/2) (by norm_num)
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [hratio,(tendsto_atTop.1 hZT) 1,
    (tendsto_atTop.1 (subcriticalSigma_atTop z hZT)) (max 1 (2*A))] with N hr hZTn hσ
  have hs : 0 < subcriticalSigma z N := zero_lt_one.trans_le ((le_max_left _ _).trans hσ)
  have hZTpos : 0 < z N*logLogN N := zero_lt_one.trans_le hZTn
  have hμ := (lt_div_iff₀ hZTpos).1 hr
  have hsq : (subcriticalSigma z N)^2 = z N*logLogN N :=
    Real.sq_sqrt hZTpos.le
  apply (le_div_iff₀ hs).2
  have hA := mul_le_mul_of_nonneg_right ((le_max_right (1:ℝ) (2*A)).trans hσ) hs.le
  nlinarith

theorem subcritical_eta_zero (z : ℕ → ℝ) (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N < 2) :
    Tendsto (subcriticalEta z) atTop (𝓝 0) :=
  (logLogRoughRankCutoff_limits z (Eventually.of_forall fun N => ⟨hz N,by linarith [hz2 N]⟩)).1

theorem subcritical_moment_zero (z : ℕ → ℝ) (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N < 2) :
    Tendsto (fun N=>roughMomentCoefficient (z N) (logLogFloor N)/
      ((logLogRoughRankCutoff z N:ℝ)+1)) atTop (𝓝 0) :=
  (logLogRoughRankCutoff_limits z (Eventually.of_forall fun N => ⟨hz N,by linarith [hz2 N]⟩)).2

theorem subcriticalRank_concentrated (rs : RosserSchoenfeldBounds) (z : ℕ → ℝ)
    (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N < 2)
    (hZT : Tendsto (fun N => z N*logLogN N) atTop atTop) :
    RankConcentrated (subcriticalRankLaw z) (subcriticalMean z) (subcriticalSigma z) := by
  have hratio := (tendsto_order.1 (subcriticalMean_ratio rs z
    (Eventually.of_forall hz))).2 2 (by norm_num)
  have hμp := (tendsto_atTop.1 (subcriticalMean_atTop rs z (Eventually.of_forall hz) hZT)) 1
  have hq : ∀ N i, 0 ≤ subcriticalQ z N i :=
    fun N i => (subcriticalQ_bounds z hz (fun N => (hz2 N).le) N i).1.le
  have hq2 : ∀ N i, subcriticalQ z N i ≤ 2/3 :=
    fun N i => (subcriticalQ_bounds z hz (fun N => (hz2 N).le) N i).2
  obtain ⟨B,hB⟩ := subcriticalQ_squareBound z hz (fun N => (hz2 N).le)
  have hB0 : 0 ≤ B := (sum_nonneg (fun i _ => sq_nonneg (subcriticalQ z 0 i))).trans (hB 0)
  refine normalizedRank_concentrated subcriticalDim (subcriticalQ z) (subcriticalSigma z)
    (B:=B) (C:=2) hB0 (by norm_num) hq hq2 hB ?_ (subcriticalSigma_atTop z hZT)
  filter_upwards [hratio,hμp,(tendsto_atTop.1 hZT) 1] with N hratioN hμN hZTN
  have hZT0 : 0 < z N*logLogN N := zero_lt_one.trans_le hZTN
  have hμ := (div_lt_iff₀ hZT0).1 hratioN
  change 0 < subcriticalMean z N ∧ subcriticalMean z N ≤ 2*(subcriticalSigma z N)^2
  rw [subcriticalSigma,Real.sq_sqrt hZT0.le]
  exact ⟨zero_lt_one.trans_le hμN,hμ.le⟩

/-- Finite or infinite geometric spread parameter, with reciprocal log-rate b. -/
theorem subcritical_normal_beta_limit (rs : RosserSchoenfeldBounds)
    (hLLT : PoissonLocalLimit) (z : ℕ → ℝ)
    (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hA : Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop) (b : ℝ)
    (hβ : Tendsto (fun N=>1/((-Real.log (subcriticalR z N))*subcriticalSigma z N)) atTop (𝓝 b)) :
    Tendsto (fun N=>subcriticalSigma z N*Dz (z N) N) atTop (𝓝 (normalPeak b)) := by
  let H := logLogRoughRankCutoff z
  let σ := subcriticalSigma z
  have hhr : ∀ᶠ N in atTop, 0 < subcriticalR z N ∧ subcriticalR z N < 1 :=
    Eventually.of_forall fun N => ⟨by unfold subcriticalR; linarith [hz N],
      by unfold subcriticalR; linarith [hz2 N]⟩
  have hσ := subcriticalSigma_atTop z hZT
  have hp := moving_normal_peak (subcriticalRankLaw z) (subcriticalR z)
    (subcriticalMean z) σ (subcriticalEta z) logLogN
    (C:=4) (b:=b) (by norm_num) hhr (logLogN_atTop.eventually_ge_atTop 1)
    (subcriticalMean_le_fourT rs z hz hz2) hσ
    (subcriticalMean_over_sigma_atTop rs z hz hZT)
    (subcritical_eta_zero z hz hz2) hβ
    (subcritical_localNormal rs hLLT z hz (fun N => (hz2 N).le) hZT)
  have hs : ∀ᶠ N in atTop, 0 < (σ N)⁻¹ :=
    (hσ.eventually_ge_atTop 1).mono fun _ h => inv_pos.mpr (zero_lt_one.trans_le h)
  have hU : ∀ ε>0,∀ᶠ N in atTop,∀ k,
      normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (logLogFloor N)))) k≤
      (normalPeak b+ε)*(σ N)⁻¹ := by
    intro ε hε
    filter_upwards [(hp ε hε).1,hσ.eventually_ge_atTop 1] with N hN hσN k
    rw [subcriticalRank_full_conv z hz hz2]
    have hσp : 0 < σ N := zero_lt_one.trans_le hσN
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hσp).2 (by simpa [mul_comm] using hN k)
  have hPeak : ∀ ε>0,∀ᶠ N in atTop,∃ k≤(logLogFloor N)^2,∀ h≤H N,
      h≤k ∧ (normalPeak b-ε)*(σ N)⁻¹≤
        normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (logLogFloor N)))) (k-h) := by
    intro ε hε
    obtain ⟨D,hD,hP⟩ := (hp ε hε).2
    filter_upwards [hP,logLogFloor_sq_dominate D,hσ.eventually_ge_atTop 1] with N hP' hDom hσN
    obtain ⟨k,hk,hk'⟩ := hP'
    refine ⟨k,by exact_mod_cast hk.trans hDom,?_⟩
    intro h hh
    have hσp : 0 < σ N := zero_lt_one.trans_le hσN
    have hshift : (h:ℝ) ≤ subcriticalEta z N*σ N := by
      unfold subcriticalEta
      change (h:ℝ) ≤ (H N:ℝ)/σ N*σ N
      rw [div_mul_cancel₀ _ hσp.ne']
      exact_mod_cast hh
    obtain ⟨hak,hl⟩ := hk' h hshift
    refine ⟨hak,?_⟩
    rw [subcriticalRank_full_conv z hz hz2,← div_eq_mul_inv]
    exact (div_le_iff₀ hσp).2 (by simpa [mul_comm] using hl)
  have h := subcritical_density_from_peaks rs z (fun N => (σ N)⁻¹)
    logLogFloor H hz hz2 hA logLogFloor_atTop logLogFloor_four_le_dyad hs
    (subcritical_moment_zero z hz hz2) hU hPeak
  simpa [div_eq_mul_inv,mul_comm] using h

/-- The nonzero finite λ crossover. -/
theorem subcritical_lambda_finite (rs : RosserSchoenfeldBounds)
    (hLLT : PoissonLocalLimit) (z : ℕ → ℝ)
    (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hA : Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop) {lam : ℝ} (hlam : 0 < lam)
    (hLam : Tendsto (fun N=>(1-z N/2)*subcriticalSigma z N) atTop (𝓝 lam)) :
    Tendsto (fun N=>subcriticalSigma z N*Dz (z N) N) atTop (𝓝 (normalPeak (1/lam))) := by
  apply subcritical_normal_beta_limit rs hLLT z hz hz2 hA hZT
  exact reciprocal_log_rate_limit (subcriticalR z) _ hlam
    (Eventually.of_forall fun N => ⟨by unfold subcriticalR; linarith [hz N],
      by unfold subcriticalR; linarith [hz2 N]⟩)
    (subcriticalSigma_atTop z hZT) hLam

/-- Large λ restores the ordinary normal peak. -/
theorem subcritical_lambda_infinite (rs : RosserSchoenfeldBounds)
    (hLLT : PoissonLocalLimit) (z : ℕ → ℝ)
    (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hA : Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop)
    (hLam : Tendsto (fun N=>(1-z N/2)*subcriticalSigma z N) atTop atTop) :
    Tendsto (fun N=>subcriticalSigma z N*Dz (z N) N) atTop (𝓝 ((Real.sqrt (2*Real.pi))⁻¹)) := by
  rw [← normalPeak_zero]
  apply subcritical_normal_beta_limit rs hLLT z hz hz2 hA hZT
  exact reciprocal_log_rate_zero (subcriticalR z) _
    (Eventually.of_forall fun N => ⟨by unfold subcriticalR; linarith [hz N],
      by unfold subcriticalR; linarith [hz2 N]⟩)
    (subcriticalSigma_atTop z hZT) hLam

/-- Vanishing λ is controlled by the sharp geometric peak (no local Gaussian
premise is needed here). -/
theorem subcritical_lambda_zero (rs : RosserSchoenfeldBounds) (z : ℕ → ℝ)
    (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hA : Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop)
    (hZT : Tendsto (fun N=>z N*logLogN N) atTop atTop)
    (hLam : Tendsto (fun N=>(1-z N/2)*subcriticalSigma z N) atTop (𝓝 0)) :
    Tendsto (fun N=>Dz (z N) N/(1-z N/2)) atTop (𝓝 1) := by
  let H := logLogRoughRankCutoff z
  let σ := subcriticalSigma z
  let r := subcriticalR z
  have hσ := subcriticalSigma_atTop z hZT
  have hq0 : ∀ N i, 0 ≤ subcriticalQ z N i :=
    fun N i => (subcriticalQ_bounds z hz (fun N => (hz2 N).le) N i).1.le
  have hq1 : ∀ N i, subcriticalQ z N i < 1 :=
    fun N i => ((subcriticalQ_bounds z hz (fun N => (hz2 N).le) N i).2).trans_lt (by norm_num)
  have hf : ∀ N k, 0 ≤ subcriticalRankLaw z N k :=
    fun N k => normalizedRank_nonneg _ (hq0 N) (hq1 N) k
  have hfs : ∀ N, HasSum (subcriticalRankLaw z N) 1 :=
    fun N => normalizedRank_hasSum _ (hq0 N) (hq1 N)
  have hhr : ∀ᶠ N in atTop, 0 < r N ∧ r N < 1 :=
    Eventually.of_forall fun N => ⟨by change 0<z N/2; linarith [hz N],
      by change z N/2<1; linarith [hz2 N]⟩
  have hp := moving_small_geom_peaks (subcriticalRankLaw z) r (subcriticalMean z)
    σ (subcriticalEta z) logLogN (C:=4) hf hfs hhr (by norm_num)
    (logLogN_atTop.eventually_ge_atTop 1) (subcriticalMean_le_fourT rs z hz hz2)
    hσ (subcriticalMean_over_sigma_atTop rs z hz hZT) (subcritical_eta_zero z hz hz2)
    hLam (subcriticalRank_concentrated rs z hz hz2 hZT)
  have hs : ∀ᶠ N in atTop, 0 < 1-z N/2 := Eventually.of_forall fun N => by linarith [hz2 N]
  have hU : ∀ ε>0,∀ᶠ N in atTop,∀ k,
      normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (logLogFloor N)))) k≤
      (1+ε)*(1-z N/2) := by
    intro ε hε
    filter_upwards [hp.1,hs] with N hN hsN k
    rw [subcriticalRank_full_conv z hz hz2]
    change conv (subcriticalRankLaw z N) (geomPMF (r N)) k ≤ _
    exact (hN k).trans (by change 1-z N/2 ≤ _; nlinarith [mul_nonneg hε.le hsN.le])
  have hPeak : ∀ ε>0,∀ᶠ N in atTop,∃ k≤(logLogFloor N)^2,∀ h≤H N,
      h≤k ∧ (1-ε)*(1-z N/2)≤
        normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (logLogFloor N)))) (k-h) := by
    intro ε hε
    obtain ⟨D,hD,hP⟩ := hp.2 ε hε
    filter_upwards [hP,logLogFloor_sq_dominate D,hσ.eventually_ge_atTop 1] with N hP' hDom hσN
    obtain ⟨k,hk,hk'⟩ := hP'
    refine ⟨k,by exact_mod_cast hk.trans hDom,?_⟩
    intro h hh
    have hσp : 0 < σ N := zero_lt_one.trans_le hσN
    have hshift : (h:ℝ) ≤ subcriticalEta z N*σ N := by
      unfold subcriticalEta
      change (h:ℝ) ≤ (H N:ℝ)/σ N*σ N
      rw [div_mul_cancel₀ _ hσp.ne']
      exact_mod_cast hh
    obtain ⟨hak,hl⟩ := hk' h hshift
    refine ⟨hak,?_⟩
    rw [subcriticalRank_full_conv z hz hz2]
    exact hl
  exact subcritical_density_from_peaks rs z (fun N => 1-z N/2)
    logLogFloor H hz hz2 hA logLogFloor_atTop logLogFloor_four_le_dyad hs
    (subcritical_moment_zero z hz hz2) hU hPeak

end
end Kucheriaviy
