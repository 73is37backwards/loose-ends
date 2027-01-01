module
public import problems.kucheriaviy_log_density.lean.BoundedPoissonRank
public import problems.kucheriaviy_log_density.lean.PrimeRankParameters
public import problems.kucheriaviy_log_density.lean.RoughRankLimit
public import problems.kucheriaviy_log_density.lean.MovingSubcriticalCore

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter Finset WeightedSperner
open scoped Topology

/-- A bounded z-loglog scale necessarily has z→0. -/
theorem bounded_loglog_weight_tendsto_zero {z : ℕ→ℝ} {a : ℝ}
    (hfinite : Tendsto (fun N=>z N*logLogN N) atTop (𝓝 a)) :
    Tendsto z atTop (𝓝 0) := by
  have h : Tendsto (fun N=>(z N*logLogN N)*(logLogN N)⁻¹) atTop (𝓝 0) := by
    simpa using hfinite.mul (tendsto_inv_atTop_zero.comp logLogN_atTop)
  apply h.congr'
  filter_upwards [logLogN_atTop.eventually_ge_atTop 1] with N hTN
  field_simp [show logLogN N≠0 by linarith]

/-- The selected odd-prime distribution then has the asserted Poisson mean. -/
theorem subcriticalMean_bounded_limit (rs : RosserSchoenfeldBounds) (z : ℕ→ℝ)
    {a : ℝ} (hz : ∀ N,0<z N)
    (hfinite : Tendsto (fun N=>z N*logLogN N) atTop (𝓝 a)) :
    Tendsto (subcriticalMean z) atTop (𝓝 a) := by
  have h : Tendsto (fun N=>subcriticalMean z N/(z N*logLogN N)*(z N*logLogN N)) atTop (𝓝 a) := by
    simpa using (subcriticalMean_ratio rs z (Eventually.of_forall hz)).mul hfinite
  apply h.congr'
  filter_upwards [logLogN_atTop.eventually_ge_atTop 1] with N hTN
  field_simp [(hz N).ne',show logLogN N≠0 by linarith]

theorem subcriticalQ_squares_bounded_limit {z : ℕ→ℝ} (hz0 : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun N=>∑ i,(subcriticalQ z N i)^2) atTop (𝓝 0) := by
  have hu : Tendsto (fun N=>primeSquareConstant*(z N)^2) atTop (𝓝 0) := by
    simpa using (hz0.pow 2).const_mul primeSquareConstant
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun N=>sum_nonneg fun i _=>sq_nonneg _
  · exact Eventually.of_forall (subcriticalQ_squares z)

/-- In particular, the subcritical dyadic denominator scale diverges. -/
theorem subcriticalDyad_scale_of_weight_zero {z : ℕ→ℝ} (hz0 : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop := by
  have hD : Tendsto (fun N=>(dyad N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (dyad_tendsto_atTop tendsto_id)
  refine tendsto_atTop.2 fun A=>?_
  filter_upwards [hD.eventually_ge_atTop (2*max A 0), (tendsto_order.1 hz0).2 1 (by norm_num)] with N hDN hzN
  have hε : 1/2≤1-z N/2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg (dyad N))
  linarith [le_max_left A 0]

/-- Relate the exact full-prime vector to the odd-prime vector used by the
Poisson residual bound. -/
theorem selectedRatio_allPrimeAt_eq_cons (z : ℝ) (Y : ℕ) :
    selectedRatio z (allPrimeAt Y) = Fin.cons (z/2) (selectedRatio z (oddPrimeAt Y)) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [selectedRatio,allPrimeAt]
  · simp [selectedRatio,allPrimeAt]

/-- The complete bounded Poisson regime of the original literal maximum.
Only the explicit published prime estimates in RS remain external. -/
theorem Dz_subcritical_bounded_poisson (rs : RosserSchoenfeldBounds) (z : ℕ→ℝ)
    {a : ℝ} (ha : 0≤a) (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hfinite : Tendsto (fun N=>z N*logLogN N) atTop (𝓝 a)) :
    Tendsto (fun N=>Dz (z N) N) atTop (𝓝 (poissonPeak a)) := by
  have hz0 := bounded_loglog_weight_tendsto_zero hfinite
  have hμ : Tendsto (fun N=>∑ i,subcriticalQ z N i) atTop (𝓝 a) :=
    subcriticalMean_bounded_limit rs z hz hfinite
  have hsq := subcriticalQ_squares_bounded_limit hz0
  have hr : Tendsto (fun N=>z N/2) atTop (𝓝 0) := by simpa using hz0.div_const 2
  have hrdom : ∀ᶠ N in atTop,0≤z N/2 ∧ z N/2<1 :=
    Eventually.of_forall fun N=>⟨by linarith [hz N],by linarith [hz2 N]⟩
  have hqdom : ∀ᶠ N in atTop,∀ i,0≤subcriticalQ z N i ∧ subcriticalQ z N i≤2/3 :=
    Eventually.of_forall fun N i=>⟨(subcriticalQ_bounds z hz (fun N=>(hz2 N).le) N i).1.le,
      (subcriticalQ_bounds z hz (fun N=>(hz2 N).le) N i).2⟩
  obtain ⟨k,hpeak,hk⟩ := normalizedRank_cons_poisson_peak subcriticalDim (subcriticalQ z) (fun N=>z N/2)
    ha hrdom hqdom hr hμ hsq
  let t : ℕ→ℕ := logLogFloor
  let H : ℕ→ℕ := fun _=>0
  have ht : Tendsto t atTop atTop := logLogFloor_atTop
  have htL : ∀ᶠ N in atTop,(t N)^4≤dyad N := logLogFloor_four_le_dyad
  have hA := subcriticalDyad_scale_of_weight_zero hz0
  have htLe : ∀ᶠ N in atTop,1≤t N ∧ (t N:ℝ)≤logLogN N := by
    filter_upwards [ht.eventually_ge_atTop 1,logLogN_atTop.eventually_ge_atTop 1] with N htN hTN
    exact ⟨htN,Nat.floor_le (by linarith : 0≤logLogN N)⟩
  have hzB : ∀ᶠ N in atTop,0≤z N ∧ z N*logLogN N≤a+1 := by
    filter_upwards [(tendsto_order.1 hfinite).2 (a+1) (by linarith)] with N hb
    exact ⟨(hz N).le,hb.le⟩
  have hMoment : Tendsto (fun N=>roughMomentCoefficient (z N) (t N)/((H N:ℝ)+1)) atTop (𝓝 0) := by
    simpa [H] using roughMomentCoefficient_bounded_limit t logLogN z (a+1) htLe logLogN_atTop hzB
  have hVec (N : ℕ) : selectedRatio (z N) (allPrimeAt (dyadCutY N (t N))) =
      Fin.cons (z N/2) (subcriticalQ z N) := selectedRatio_allPrimeAt_eq_cons _ _
  have hU : ∀ ε>0,∀ᶠ N in atTop,∀ j,
      normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (t N)))) j≤poissonPeak a+ε := by
    intro ε hε
    filter_upwards [hk ε hε] with N hN j
    rw [hVec N]
    exact hN.1 j
  have hL : ∀ ε>0,∀ᶠ N in atTop,∃ j≤(t N)^2,∀ h≤H N,
      h≤j ∧ poissonPeak a-ε≤normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (t N)))) (j-h) := by
    intro ε hε
    filter_upwards [hk ε hε,ht.eventually_ge_atTop (k+1)] with N hN htN
    have ht0 : 0<t N := by omega
    have hkN : k≤t N := by omega
    refine ⟨k,hkN.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ ht0),?_⟩
    intro h hh
    have h0 : h=0 := by dsimp [H] at hh; omega
    subst h
    rw [Nat.sub_zero,hVec N]
    exact ⟨Nat.zero_le _,hN.2⟩
  have h := subcritical_density_from_peaks rs z (fun _=>1) t H hz hz2 hA ht htL
    (Eventually.of_forall fun _=>by norm_num) hMoment
    (fun ε hε=>by simpa using hU ε hε) (fun ε hε=>by simpa using hL ε hε)
  simpa using h

end
end Kucheriaviy
