module
public import problems.kucheriaviy_log_density.lean.OddProductDyadic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter WeightedSperner
open scoped Topology

theorem dyadicProductMass_positive {z : ℝ} (hz : 0≤z) (hz2 : z≤5/2)
    {N t : ℕ} (hN : 1≤N) : 0<
      normalizer (selectedRatio z (oddPrimeAt (dyadCutY N t)))*
      roughMassCutoff z (dyadCutY N t) N := by
  apply mul_pos (normalizer_pos _ (fun i=>(oddPrimeRatio_lt_one hz hz2 _ i).2))
  have hm : 1∈roughSetCutoff (dyadCutY N t) N := by
    refine (mem_roughSetCutoff _ _ _).2 ⟨by decide,hN,?_⟩
    intro p hp hdiv
    have := Nat.dvd_one.mp hdiv
    have := hp.two_le
    omega
  have hh := single_le_sum (f:=weight z) (fun b _=>weight_nonneg hz b) hm
  have h1 : weight z 1=1 := by simp [weight,Omega]
  rw [h1] at hh
  exact zero_lt_one.trans_le hh

/-- The same unrestricted odd product mass approximates the odd weight both at
N and at its dyadic truncation. -/
theorem dyadic_odd_full_ratio (z : ℕ→ℝ) (t : ℕ→ℕ)
    (rs : RosserSchoenfeldBounds) (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N)
    (hR : Tendsto (fun N=>roughMassCutoff (z N) (dyadCutY N (t N)) (N/2^(2*dyadCutJ N (t N)))/
      roughMassCutoff (z N) (dyadCutY N (t N)) N) atTop (𝓝 1)) :
    Tendsto (fun N=>oddWeightSum (z N) N/
      (normalizer (selectedRatio (z N) (oddPrimeAt (dyadCutY N (t N))))*
        roughMassCutoff (z N) (dyadCutY N (t N)) N)) atTop (𝓝 1) := by
  have hmain := dyadic_odd_product_ratio z t rs hz hz2 ht hL hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds
  · exact Eventually.of_forall fun N=>div_le_div_of_nonneg_right
      (oddWeight_mono (hz N) (Nat.div_le_self _ _))
      (mul_nonneg (normalizer_pos _ (fun i=>(oddPrimeRatio_lt_one (hz N) (hz2 N) _ i).2)).le
        (roughMass_nonneg (hz N) _ _))
  · filter_upwards [ht.eventually_ge_atTop (1:ℕ),hL,eventually_ge_atTop (1:ℕ)] with N h h' hN
    let Y := dyadCutY N (t N)
    let p := oddPrimeAt Y
    have hY : 2≤Y := dyadCutY_ge_two h h'
    have hU := oddWeight_selected_upper (fun i=>(oddPrimeAt_spec Y i).1) (oddPrimeAt_injective Y)
      (hz N) (fun i=>(oddPrimeRatio_lt_one (hz N) (hz2 N) Y i).2) N
    rw [roughOddMass_eq_cutoff hY (fun i=>(oddPrimeAt_spec Y i).1)
      (oddPrimeAt_odd Y) (fun i=>(oddPrimeAt_spec Y i).2.2)
      (fun r hr ho hle=>oddPrimeAt_cover hr ho hle)] at hU
    apply (div_le_iff₀ (dyadicProductMass_positive (hz N) (hz2 N) hN)).2
    simpa using hU

theorem dyadic_odd_ratio_one_from_rough (z : ℕ→ℝ) (t J : ℕ→ℕ)
    (rs : RosserSchoenfeldBounds) (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N)
    (hJ : ∀ᶠ N in atTop,J N≤dyadCutJ N (t N))
    (hR : Tendsto (fun N=>roughMassCutoff (z N) (dyadCutY N (t N)) (N/2^(2*dyadCutJ N (t N)))/
      roughMassCutoff (z N) (dyadCutY N (t N)) N) atTop (𝓝 1)) :
    Tendsto (fun N=>oddWeightSum (z N) (N/2^J N)/oddWeightSum (z N) N) atTop (𝓝 1) := by
  have hmain := dyadic_odd_product_ratio z t rs hz hz2 ht hL hR
  have hfull := dyadic_odd_full_ratio z t rs hz hz2 ht hL hR
  have hdiv := hmain.div hfull one_ne_zero
  have hLow : Tendsto (fun N=>oddWeightSum (z N) (N/2^dyadCutJ N (t N))/oddWeightSum (z N) N)
      atTop (𝓝 1) := by
    have hh := hdiv.congr' (f₂:=fun N=>oddWeightSum (z N) (N/2^dyadCutJ N (t N))/oddWeightSum (z N) N) (by
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      have hh := (dyadicProductMass_positive (hz N) (hz2 N) hN (t:=t N)).ne'
      have hO := (oddWeightSum_positive (hz N) hN).ne'
      simp only [Pi.div_apply]
      field_simp [hh,hO]
      rw [mul_assoc,mul_div_cancel_right₀ _ hh])
    simpa using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds
  · filter_upwards [hJ] with N h
    have hdiv : N/2^dyadCutJ N (t N)≤N/2^J N :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h) (by positivity)
    have hO : 0≤oddWeightSum (z N) N := by
      unfold oddWeightSum; exact sum_nonneg fun a _=>weight_nonneg (hz N) a
    exact div_le_div_of_nonneg_right (oddWeight_mono (hz N) hdiv) hO
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    apply (div_le_iff₀ (oddWeightSum_positive (hz N) hN)).2
    rw [one_mul]
    exact oddWeight_mono (hz N) (Nat.div_le_self _ _)

theorem dyadic_odd_product_inverse (z : ℕ→ℝ) (t : ℕ→ℕ)
    (rs : RosserSchoenfeldBounds) (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N)
    (hR : Tendsto (fun N=>roughMassCutoff (z N) (dyadCutY N (t N)) (N/2^(2*dyadCutJ N (t N)))/
      roughMassCutoff (z N) (dyadCutY N (t N)) N) atTop (𝓝 1)) :
    Tendsto (fun N=> (normalizer (selectedRatio (z N) (oddPrimeAt (dyadCutY N (t N))))*
        roughMassCutoff (z N) (dyadCutY N (t N)) N) / oddWeightSum (z N) N) atTop (𝓝 1) := by
  have h := (dyadic_odd_full_ratio z t rs hz hz2 ht hL hR).inv₀ one_ne_zero
  simpa [inv_div] using h

end
end Kucheriaviy
