module
public import problems.kucheriaviy_log_density.lean.OddProductLimits
public import problems.kucheriaviy_log_density.lean.RoughShellLimit
public import problems.kucheriaviy_log_density.lean.SubcriticalOptimization
public import problems.kucheriaviy_log_density.lean.SubcriticalDenominator
public import problems.kucheriaviy_log_density.lean.AdaptiveDyad
public import problems.kucheriaviy_log_density.lean.MassDensityIdentity

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter WeightedSperner
open scoped Topology

theorem dyadic_rough_ratio_twoJ (rs : RosserSchoenfeldBounds) (z : ℕ→ℝ) (t : ℕ→ℕ)
    (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N) :
    Tendsto (fun N=>roughMassCutoff (z N) (dyadCutY N (t N)) (N/2^(2*dyadCutJ N (t N)))/
      roughMassCutoff (z N) (dyadCutY N (t N)) N) atTop (𝓝 1) := by
  exact dyadic_roughMass_ratio_limit rs id t (fun N=>2*dyadCutJ N (t N)) z
    (Eventually.of_forall fun N=>⟨hz N,hz2 N⟩) ht hL (Eventually.of_forall fun _=>le_rfl)

theorem dyadic_odd_ratio_one (z : ℕ→ℝ) (t J : ℕ→ℕ)
    (rs : RosserSchoenfeldBounds) (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N)
    (hJ : ∀ᶠ N in atTop,J N≤dyadCutJ N (t N)) :
    Tendsto (fun N=>oddWeightSum (z N) (N/2^J N)/oddWeightSum (z N) N) atTop (𝓝 1) :=
  dyadic_odd_ratio_one_from_rough z t J rs hz hz2 ht hL hJ
    (dyadic_rough_ratio_twoJ rs z t hz hz2 ht hL)

/-- The subcritical denominator is asymptotically geometric whenever
(1-z/2) log₂ N diverges. -/
theorem subcritical_denominator_actual (rs : RosserSchoenfeldBounds) (z : ℕ→ℝ)
    (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hA : Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop) :
    Tendsto (fun N=>(1-z N/2)*totalWeight (z N) N/oddWeightSum (z N) N) atTop (𝓝 1) := by
  let t : ℕ→ℕ := fun N=>adaptiveT (dyad N) ((dyad N:ℝ)*(1-z N/2))
  let J : ℕ→ℕ := fun N=>dyadCutJ N (t N)
  have hL : Tendsto dyad atTop atTop := dyad_tendsto_atTop tendsto_id
  have ht : Tendsto t atTop atTop := adaptiveT_tendsto hL hA
  have htL : ∀ᶠ N in atTop,(t N)^4≤dyad N := Eventually.of_forall fun N=>adaptive_four_le_L _ _
  have hO := dyadic_odd_ratio_one z t J rs (fun N=>(hz N).le)
    (fun N=>by linarith [hz2 N]) ht htL (Eventually.of_forall fun _=>le_rfl)
  have hTail' : Tendsto (fun N=>(z N/2)^(J N)) atTop (𝓝 0) :=
    adaptive_subcritical_tail hL (Eventually.of_forall fun N=>⟨by linarith [hz N],by linarith [hz2 N]⟩) hA
  have hTail : Tendsto (fun N=>(z N/2)^(J N+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTail'
    · exact Eventually.of_forall fun N=>pow_nonneg (by linarith [hz N]) _
    · exact Eventually.of_forall fun N=>by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (by linarith [hz N]) _) (by linarith [hz2 N])
  exact subcritical_denominator_ratio (Eventually.of_forall fun N=>⟨(hz N).le,hz2 N⟩)
    (Eventually.of_forall fun _=>le_rfl) hO hTail

/-- All arithmetic and denominator parts of the moving subcritical result.
The sole remaining input to this theorem is the normalized-rank peak estimate. -/
theorem subcritical_density_from_peaks (rs : RosserSchoenfeldBounds) (z s : ℕ→ℝ)
    (t H : ℕ→ℕ) {M : ℝ} (hz : ∀ N,0<z N) (hz2 : ∀ N,z N<2)
    (hA : Tendsto (fun N=>(dyad N:ℝ)*(1-z N/2)) atTop atTop)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N)
    (hs : ∀ᶠ N in atTop,0<s N)
    (hMoment : Tendsto (fun N=>roughMomentCoefficient (z N) (t N)/((H N:ℝ)+1)) atTop (𝓝 0))
    (hU : ∀ ε>0,∀ᶠ N in atTop,∀ k,
      normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (t N)))) k≤(M+ε)*s N)
    (hPeak : ∀ ε>0,∀ᶠ N in atTop,∃ k≤(t N)^2,∀ h≤H N,
      h≤k ∧ (M-ε)*s N≤normalizedRank (selectedRatio (z N) (allPrimeAt (dyadCutY N (t N)))) (k-h)) :
    Tendsto (fun N=>Dz (z N) N/s N) atTop (𝓝 M) := by
  let Y : ℕ→ℕ := fun N=>dyadCutY N (t N)
  let J : ℕ→ℕ := fun N=>dyadCutJ N (t N)
  let d : ℕ→ℕ := fun N=>oddPrimeCount (Y N)
  let p : ∀N,Fin (d N+1)→ℕ := fun N=>allPrimeAt (Y N)
  let pOdd : ∀N,Fin (d N)→ℕ := fun N=>oddPrimeAt (Y N)
  let B : ℕ→Finset ℕ := fun N=>roughGoodSetCutoff (Y N) (N/2^J N) (H N)
  let R : ℕ→ℝ := fun N=>roughMassCutoff (z N) (Y N) N
  let G : ℕ→ℝ := fun N=>roughGoodMass (z N) (Y N) (N/2^J N) (H N)
  have hz0 : ∀ N,0≤z N := fun N=>(hz N).le
  have hz5 : ∀ N,z N≤5/2 := fun N=>by linarith [hz2 N]
  have hZ := dyadic_odd_product_inverse z t rs hz0 hz5 ht hL
    (dyadic_rough_ratio_twoJ rs z t hz0 hz5 ht hL)
  have hDen := subcritical_denominator_actual rs z hz hz2 hA
  have hGood : Tendsto (fun N=>G N/R N) atTop (𝓝 1) :=
    dyadic_roughGoodMass_ratio_limit rs id t J H z
      (Eventually.of_forall fun N=>⟨hz0 N,hz5 N⟩) ht hL
      (Eventually.of_forall fun N=>by dsimp [J,dyadCutJ]; omega) hMoment
  have hY2 : ∀ᶠ N in atTop,2≤Y N := by
    filter_upwards [ht.eventually_ge_atTop (1:ℕ),hL] with N h h'
    exact dyadCutY_ge_two h h'
  have hNumGood : Tendsto (fun N=>normalizer (selectedRatio (z N) (pOdd N))*G N/
      oddWeightSum (z N) N) atTop (𝓝 1) := by
    have hh := hZ.mul hGood
    have h := hh.congr' (f₂:=fun N=>normalizer (selectedRatio (z N) (pOdd N))*G N/
      oddWeightSum (z N) N) (by
        filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
        have hR : 0<R N := zero_lt_one.trans_le (roughMass_one_le (hz0 N) _ _ hN)
        change (normalizer (selectedRatio (z N) (pOdd N))*R N/oddWeightSum (z N) N)*(G N/R N) =
          normalizer (selectedRatio (z N) (pOdd N))*G N/oddWeightSum (z N) N
        field_simp [hR.ne'])
    simpa using h
  have hα : Tendsto (fun N=>selectedUpperFactor (z N) (p N) N) atTop (𝓝 1) := by
    have h := selected_factor_cons_two_tendsto pOdd z R
      (Eventually.of_forall fun N=>⟨hz0 N,hz2 N⟩) hZ hDen
    apply h.congr'
    filter_upwards [hY2] with N hY
    have he := roughMass_eq_cutoff (N:=N) (allPrimeAt_prime (Y N)) (allPrimeAt_le hY)
      (fun r hr hle=>allPrimeAt_cover hr hle) (z N)
    change normalizer (selectedRatio (z N) (p N))*R N/totalWeight (z N) N =
      normalizer (selectedRatio (z N) (p N))*roughMass (z N) (p N) N/totalWeight (z N) N
    rw [he]
  have hβ : Tendsto (fun N=>selectedLowerFactor (z N) (p N) N (B N)) atTop (𝓝 1) :=
    selected_factor_cons_two_tendsto pOdd z G (Eventually.of_forall fun N=>⟨hz0 N,hz2 N⟩) hNumGood hDen
  have hBrough : ∀ᶠ N in atTop,∀ b,b∈B N→selectedRough (p N) b := by
    filter_upwards [hY2] with N hY b hb
    have hb' : b∈roughSetCutoff (Y N) (N/2^J N) := (mem_filter.mp hb).1
    have hb'' : b∈roughSet (p N) (N/2^J N) := by
      rwa [roughSet_eq_cutoff (allPrimeAt_prime (Y N)) (allPrimeAt_le hY)
        (fun r hr hle=>allPrimeAt_cover hr hle)]
    exact (mem_roughSet.mp hb'').2
  have hlower : ∀ ε>0,∀ᶠ N in atTop,∃ k,∀ b∈B N,b*(Y N)^k≤N ∧ Omega b≤k ∧
        (M-ε)*s N≤normalizedRank (selectedRatio (z N) (p N)) (k-Omega b) := by
    intro ε hε
    filter_upwards [hPeak ε hε,ht.eventually_ge_atTop (1:ℕ)] with N h ht'
    obtain ⟨k,hk,hk'⟩ := h
    refine ⟨k,?_⟩
    intro b hb
    have hb' := mem_filter.mp hb
    have hbN := (mem_roughSetCutoff _ _ _).1 hb'.1
    have hh := dyad_cut_power (N:=N) (show 0<t N by omega) hk
    have Hk := hk' (Omega b) hb'.2
    exact ⟨(Nat.mul_le_mul hbN.2.1 hh).trans (Nat.div_mul_le_self _ _),Hk.1,Hk.2⟩
  have h := subcritical_scaled_limit d Y p z s B (fun N=>allPrimeAt_prime (Y N))
    (fun N=>allPrimeAt_injective (Y N)) hz
    (fun N i=>(allPrimeRatio_bounds (hz N) (hz2 N) (Y N) i).2)
    (Eventually.of_forall fun N=>by dsimp [Y,dyadCutY]; positivity)
    (hY2.mono fun N h=>allPrimeAt_le h) hBrough hs hα hβ hU hlower
  apply h.congr'
  filter_upwards with N
  change ((candidateMasses (z N) N).max' (candidates_nonempty (z N) N) /
    totalWeight (z N) N) / s N = Dz (z N) N / s N
  exact congrArg (fun x : ℝ => x / s N) (maximumDensity_eq_Dz (hz N).le N)

end
end Kucheriaviy
