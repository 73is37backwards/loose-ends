module

public import problems.erdos_gpf_exponent_irrationality.lean.MeanFinite
public import problems.erdos_gpf_exponent_irrationality.lean.SmallSmooth

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset Filter
open scoped Topology

def roughSum (X L : ℕ) : ℝ :=
  ∑ p∈highPrimes X L, ((roughSets (cofactorBound X p) p).card:ℝ)

theorem high_prime_band_eq (X : ℕ) (e : ℝ) :
    highPrimes X (powFloor X e) = primeBand X e 1 := by
  have h : powFloor X 1=X := by simp [powFloor,Real.rpow_one]
  simp [highPrimes,primeBand,h]

theorem roughSum_eventual_bound (hP : PrimeEstimates) {e : ℝ} (he : 0<e) (he1 : e≤1) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℕ in atTop,
      roughSum X (powFloor X e) ≤ D*X/Real.log X := by
  obtain ⟨C,hC,hcheb⟩ := hP.cheb
  let B := Real.log (1/e)+1
  have hB : 0<B := by
    have hl := Real.log_nonneg ((one_le_div he).mpr he1)
    dsimp [B]; linarith
  have hlim := prime_band_tendsto hP he he1
  have hev : ∀ᶠ X : ℕ in atTop, ∑ q∈highPrimes X (powFloor X e),(q:ℝ)⁻¹ ≤ B := by
    have h := hlim.eventually (gt_mem_nhds (show Real.log (1/e)<B by dsimp [B]; linarith))
    filter_upwards [h] with X hX
    rw [high_prime_band_eq]
    exact hX.le
  refine ⟨C+(C*Real.exp B/e)*B,by positivity,?_⟩
  have h2 : ∀ᶠ X : ℕ in atTop, 2≤powFloor X e := (tendsto_atTop.1 (tendsto_powFloor he)) 2
  filter_upwards [hev,h2,eventually_ge_atTop (2:ℕ)] with X hsum hpow hX
  let L:=powFloor X e
  have hx' : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hlogx := Real.log_pos hx'
  have hbound : ∀ p ∈ highPrimes X L,
      ((roughSets (cofactorBound X p) p).card:ℝ) ≤
        1+(C*Real.exp B/e)*((X:ℝ)/Real.log X)*(p:ℝ)⁻¹ := by
    intro p hp
    have hp' := mem_highPrimes.mp hp
    have hp2 : 2≤p := by omega
    have hpR : (0:ℝ)<p := by exact_mod_cast hp'.2.2.pos
    let Y:=cofactorBound X p
    have hYX : Y≤X := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    have hsub : highPrimes Y p⊆highPrimes X L := by
      intro q hq
      have hq' := mem_highPrimes.mp hq
      exact mem_highPrimes.mpr ⟨hp'.1.trans hq'.1,hq'.2.1.trans hYX,hq'.2.2⟩
    have hs : ∑ q∈highPrimes Y p,(q:ℝ)⁻¹ ≤ B :=
      (sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hnot; positivity)).trans hsum
    have heR : (X:ℝ)^e < p := (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg X) _)).mp hp'.1
    have hlp : e * Real.log X ≤ Real.log p := by
      have hh := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0<(X:ℝ)) _) heR.le
      rwa [Real.log_rpow (by linarith : 0<(X:ℝ))] at hh
    have hY : (Y:ℝ)≤(X:ℝ)/p := (by exact_mod_cast (Nat.sub_le (X/p) 1) : (Y:ℝ)≤(X/p:ℕ)).trans Nat.cast_div_le
    have hpLog : 0<Real.log p := Real.log_pos (by exact_mod_cast (show 1<p by omega))
    calc
      _ ≤ 1 + C*Y/Real.log p * Real.exp (∑ q∈highPrimes Y p,(q:ℝ)⁻¹) := rough_card_real_bound hC hcheb hp2 Y
      _ ≤ 1 + C*Y/Real.log p * Real.exp B := by
        gcongr
      _ ≤ 1 + C*Y/(e*Real.log X) * Real.exp B := by
        gcongr
      _ ≤ 1 + C*((X:ℝ)/p)/(e*Real.log X)*Real.exp B := by
        gcongr
      _ = _ := by ring
  have hrec : ∑ p∈highPrimes X L,(p:ℝ)⁻¹≤B := hsum
  have hcount : ((highPrimes X L).card:ℝ)≤C*X/Real.log X := by
    have h1 : ((highPrimes X L).card:ℝ)≤primeCount X := by
      unfold highPrimes primeCount
      exact_mod_cast card_filter_le _ _
    exact h1.trans (hcheb X hX)
  calc
    roughSum X L ≤ ∑ p∈highPrimes X L, (1+(C*Real.exp B/e)*((X:ℝ)/Real.log X)*(p:ℝ)⁻¹) := sum_le_sum hbound
    _ = ((highPrimes X L).card:ℝ)+(C*Real.exp B/e)*((X:ℝ)/Real.log X)*∑ p∈highPrimes X L,(p:ℝ)⁻¹ := by
      rw [sum_add_distrib,←mul_sum,sum_const]
      simp
    _ ≤ C*X/Real.log X+(C*Real.exp B/e)*((X:ℝ)/Real.log X)*B := by gcongr
    _ = _ := by ring

theorem roughSum_norm_tendsto (hP : PrimeEstimates) {e : ℝ} (he : 0<e) (he1 : e≤1) :
    Tendsto (fun X : ℕ => roughSum X (powFloor X e)/(X:ℝ)) atTop (𝓝 0) := by
  obtain ⟨D,hD,hbound⟩ := roughSum_eventual_bound hP he he1
  have hlim : Tendsto (fun X : ℕ => D / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall (fun X => div_nonneg (sum_nonneg fun p hp => Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [hbound,eventually_ge_atTop (2:ℕ)] with X hb hX
    have hx : (X:ℝ)≠0 := by exact_mod_cast (show X≠0 by omega)
    refine (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)).trans_eq ?_
    field_simp

theorem sqrt_norm_tendsto : Tendsto (fun X : ℕ => (X:ℝ)^(1/2:ℝ)/(X:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y:=(1/2:ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  change (X:ℝ)^(-(1/2:ℝ)) = _
  rw [←show (1/2:ℝ)-1= -(1/2:ℝ) by norm_num,Real.rpow_sub hx,Real.rpow_one]

theorem ap_diff_tendsto_zero (hP : PrimeEstimates) {M r : ℕ} (hM : 0<M) (hr : r<M) :
    Tendsto (fun X : ℕ => ((inputAP M r X).card:ℝ)/X - ((inputSet X).card:ℝ)/X/M) atTop (𝓝 0) := by
  obtain ⟨C,hC,hlog⟩ := hP.logPrimeVal
  rw [Metric.tendsto_nhds]
  intro η hη
  let e := min (1/2:ℝ) (η/(16*C))
  have he : 0<e := lt_min (by norm_num) (by positivity)
  have he1 : e≤1 := (min_le_left _ _).trans (by norm_num)
  have heη : e≤η/(16*C) := min_le_right _ _
  have heη' : 4*C*e≤η/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<16*C)).mp heη
    nlinarith only [hh]
  have hrough : ∀ᶠ X : ℕ in atTop, roughSum X (powFloor X e)/X < η/8 :=
    (roughSum_norm_tendsto hP he he1).eventually (gt_mem_nhds (by positivity))
  have hsqrt : ∀ᶠ X : ℕ in atTop, (X:ℝ)^(1/2:ℝ)/X < η/8 :=
    sqrt_norm_tendsto.eventually (gt_mem_nhds (by positivity))
  have hL : ∀ᶠ X : ℕ in atTop, max M 2≤powFloor X e := (tendsto_atTop.1 (tendsto_powFloor he)) _
  filter_upwards [hrough,hsqrt,hL,eventually_ge_atTop (2:ℕ)] with X hrough' hsqrt' hL' hX
  rw [Real.dist_eq,sub_zero]
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hLM : M≤powFloor X e := le_max_left _ _ |>.trans hL'
  have hL2 : 2≤powFloor X e := le_max_right _ _ |>.trans hL'
  have herr := input_ap_error (X:=X) (L:=powFloor X e) hM hr hLM
  have hsmall := small_smooth_count hC he hlog hX hL2
  have hsmall' : ((smoothSet X (powFloor X e)).card:ℝ)/X ≤ (X:ℝ)^(1/2:ℝ)/X + 2*C*e := by
    apply ((div_le_div_iff_of_pos_right hx).2 hsmall).trans_eq
    rw [add_div]
    field_simp
  have herror : |((inputAP M r X).card:ℝ)/X-((inputSet X).card:ℝ)/X/M| ≤
      2*(((smoothSet X (powFloor X e)).card:ℝ)/X) + 2*roughSum X (powFloor X e)/X := by
    have hdiv := div_le_div_of_nonneg_right herr hx.le
    have hrewrite : |((inputAP M r X).card:ℝ)/X-((inputSet X).card:ℝ)/X/M| =
        |((inputAP M r X).card:ℝ)-((inputSet X).card:ℝ)/M|/X := by
      calc
        _ = |(((inputAP M r X).card:ℝ)-((inputSet X).card:ℝ)/M)/X| := by congr 1; ring
        _ = _ := by rw [abs_div,abs_of_nonneg hx.le]
    rw [hrewrite]
    unfold roughSum
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    rw [mul_div_assoc]
    exact hdiv
  rw [mul_div_assoc] at herror
  linarith [herror,hsmall',hsqrt',hrough',heη']

end ErdosGPF
