module
public import problems.kucheriaviy_log_density.lean.CriticalMaximum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter
open scoped Topology

theorem maximumMass_one_le (z : ℝ) {N : ℕ} (hN : 0 < N) : 1 ≤ maximumMass z N := by
  have hh := mass_le_maximum z N {1} (by simp; omega) (by simp [Primitive])
  simpa [weight, Omega] using hh

theorem totalWeight_one_le {z : ℝ} (hz : 0 ≤ z) {N : ℕ} (hN : 0 < N) :
    1 ≤ totalWeight z N := by
  unfold totalWeight
  have h := single_le_sum (f:=weight z) (fun a _ => weight_nonneg hz a)
    (show 1 ∈ Icc 1 N by simp; omega)
  simpa [weight, Omega] using h

/-- All sufficiently small odd cores can be pushed at least j steps up
their doubling chains; their distinct tops form a primitive subset. -/
theorem supercritical_top_rank_lower {z : ℝ} (hz : 2 ≤ z) (N j : ℕ) :
    (z/2)^j * oddWeightSum z (N/2^j) ≤ maximumMass z N := by
  classical
  let S := (Icc 1 (N/2^j)).filter Odd
  have hs : ∀ a ∈ S, 0 < a ∧ a ≤ N ∧ Odd a ∧ j ≤ Nat.log 2 (N/a) := by
    intro a ha
    obtain ⟨hb,ho⟩ := mem_filter.mp ha
    obtain ⟨h1,hb⟩ := mem_Icc.mp hb
    have hmul := Nat.mul_le_of_le_div (2^j) a N hb
    have hpow : 2^j ≤ N/a := Nat.le_div_iff_mul_le (by omega : 0<a) |>.mpr (by simpa [Nat.mul_comm] using hmul)
    exact ⟨by omega, (Nat.div_le_self N _).trans' hb, ho,
      Nat.le_log_of_pow_le (by decide) hpow⟩
  have hi : Set.InjOn (topOf N) (↑S : Set ℕ) := by
    intro a ha b hb he
    exact odd_pow_cancel (hs a ha).2.2.1 (hs b hb).2.2.1 he
  have hsub : S.image (topOf N) ⊆ topInterval N := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact topOf_bounds (hs b hb).1 (hs b hb).2.1
  have htop : (∑ a ∈ topInterval N, weight z a) = maximumMass z N := by
    rw [top_sum_eq_sub, maximum_supercritical hz]
  rw [← htop, oddWeightSum, mul_sum]
  change (∑ a ∈ S, (z/2)^j * weight z a) ≤ _
  calc
    _ ≤ ∑ a ∈ S, weight z (topOf N a) := by
      apply sum_le_sum
      intro a ha
      unfold topOf
      rw [weight_mul_two_pow (ne_of_gt (hs a ha).1)]
      rw [mul_comm ((z/2)^j)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ z/2)
        (hs a ha).2.2.2) (weight_nonneg (by linarith) a)
    _ = ∑ a ∈ S.image (topOf N), weight z a := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_nonneg (by linarith) _)

theorem supercritical_dyad_lower {z : ℝ} (hz : 2 ≤ z) {N : ℕ} (hN : 0<N) :
    (z/2)^(dyad N) ≤ maximumMass z N := by
  have hpow : (2:ℕ)^(dyad N) ≤ N := Nat.pow_log_le_self 2 (ne_of_gt hN)
  have hc : 1 ≤ N / 2^(dyad N) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hpow)
  have hodd : 1 ≤ oddWeightSum z (N / 2^(dyad N)) := by
    unfold oddWeightSum
    have h := single_le_sum (f:=weight z) (fun a _ => weight_nonneg (by linarith) a)
      (show 1 ∈ (Icc 1 (N / 2^(dyad N))).filter Odd by simp [hc])
    simpa [weight, Omega] using h
  have hh := supercritical_top_rank_lower hz N (dyad N)
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ (z/2)^dyad N) hodd).trans hh

/-- Exact supercritical ratios, avoiding cancellation of asymptotic equivalents. -/
theorem supercritical_ratios {z : ℝ} (hz : 2 < z) {N : ℕ} (hN : 0<N) :
    maximumDensity z N / (1-(z/2)⁻¹) =
      (1-(oddWeightSum z N / maximumMass z N)/(z/2))⁻¹ ∧
    (z/2)*(1-maximumDensity z N) =
      (1-oddWeightSum z N / maximumMass z N) /
        (1-(oddWeightSum z N / maximumMass z N)/(z/2)) := by
  let r := z/2
  let W := maximumMass z N
  let S := totalWeight z N
  let O := oddWeightSum z N
  have hr : 1 < r := by dsimp [r]; linarith
  have hw : 0 < W := lt_of_lt_of_le zero_lt_one (maximumMass_one_le z hN)
  have hs : 0 < S := lt_of_lt_of_le zero_lt_one (totalWeight_one_le (by linarith) hN)
  have he : r*W = (r-1)*S+O := by
    have h := maximum_supercritical_formula hz.le N
    change W = (1-r⁻¹)*S + r⁻¹*O at h
    field_simp [ne_of_gt (show 0<r by linarith)] at h
    linarith
  have hden : 0 < 1-(O/W)/r := by
    have hx : (O/W)/r < 1 := by
      apply (div_lt_iff₀ (show 0<r by linarith)).2
      apply (div_lt_iff₀ hw).2
      nlinarith [mul_pos (sub_pos.mpr hr) hs]
    linarith
  have hi : 0 < 1-r⁻¹ := by
    rw [inv_eq_one_div, sub_pos]
    exact (div_lt_one (by linarith : 0<r)).2 hr
  change W/S/(1-r⁻¹) = (1-O/W/r)⁻¹ ∧
    r*(1-W/S) = (1-O/W)/(1-O/W/r)
  have hprod : 0 < W*r-O := by nlinarith [mul_pos (sub_pos.mpr hr) hs]
  have hprod' : 0 < r*W-O := by simpa [mul_comm] using hprod
  constructor
  · field_simp [ne_of_gt hprod, ne_of_gt hprod', ne_of_gt hw, ne_of_gt hs, ne_of_gt hden,
       ne_of_gt hi, ne_of_gt (show 0<r by linarith)]
    nlinarith [he]
  · field_simp [ne_of_gt hprod, ne_of_gt hprod', ne_of_gt hw, ne_of_gt hs, ne_of_gt hden,
       ne_of_gt (show 0<r by linarith)]
    nlinarith [he]

/-- Prime factors are at least two, so Ω never exceeds the dyadic rank. -/
theorem omega_le_dyad {a N : ℕ} (ha : 0<a) (hN : a≤N) : Omega a ≤ dyad N := by
  apply Nat.le_log_of_pow_le (by decide : 1<2)
  unfold Omega
  have hh : 2^a.primeFactorsList.length ≤ a.primeFactorsList.prod :=
    List.pow_length_le_prod _ _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList (ne_of_gt ha)] at hh
  exact hh.trans hN

theorem weight_div_dyad_eq {z : ℝ} (hz : 0<z) {a N : ℕ} (ha : 0<a) (hN : a≤N) :
    weight z a / (z/2)^dyad N = ((2:ℝ)^dyad N / (a:ℝ)) / z^(dyad N-Omega a) := by
  have hk := omega_le_dyad ha hN
  have he : z^dyad N = z^Omega a * z^(dyad N-Omega a) := by
    rw [← pow_add]
    congr 1
    omega
  unfold weight
  rw [div_pow, he]
  field_simp [ne_of_gt hz]

/-- Relative to the mass of the largest power of two, the total odd mass
decreases with z.  Thus fixed-weight estimates are uniform away from 2,
even for z tending to infinity. -/
theorem odd_div_dyad_antitone {z₀ z : ℝ} (hz₀ : 0<z₀) (hzz : z₀≤z) (N : ℕ) :
    oddWeightSum z N / (z/2)^dyad N ≤ oddWeightSum z₀ N / (z₀/2)^dyad N := by
  unfold oddWeightSum
  rw [sum_div, sum_div]
  apply sum_le_sum
  intro a ha
  have hh := mem_Icc.mp (mem_filter.mp ha).1
  rw [weight_div_dyad_eq (hz₀.trans_le hzz) (by omega) hh.2,
    weight_div_dyad_eq hz₀ (by omega) hh.2]
  apply div_le_div_of_nonneg_left (by positivity) (pow_pos hz₀ _)
  exact pow_le_pow_left₀ hz₀.le hzz _

/-- All supercritical asymptotics follow from the sole vanishing odd/top ratio.
The second identity is relative even if z diverges. -/
theorem supercritical_limits {ι : Type*} {l : Filter ι} (z : ι → ℝ) (N : ι → ℕ)
    (hz : ∀ᶠ i in l, 2<z i) (hN : ∀ᶠ i in l, 0<N i)
    (hx : Tendsto (fun i => oddWeightSum (z i) (N i) / maximumMass (z i) (N i)) l (𝓝 0)) :
    Tendsto (fun i => maximumDensity (z i) (N i)/(1-(z i/2)⁻¹)) l (𝓝 1) ∧
    Tendsto (fun i => (z i/2)*(1-maximumDensity (z i) (N i))) l (𝓝 1) := by
  let x (i : ι) := oddWeightSum (z i) (N i) / maximumMass (z i) (N i)
  have hy : Tendsto (fun i => x i/(z i/2)) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    · filter_upwards [hz,hN] with i hzi hNi
      have ho : 0≤oddWeightSum (z i) (N i) := by
        unfold oddWeightSum
        exact sum_nonneg fun a _ => weight_nonneg (by linarith) a
      exact div_nonneg (div_nonneg ho (le_trans zero_le_one (maximumMass_one_le _ hNi))) (by linarith)
    · filter_upwards [hz,hN] with i hzi hNi
      have ho : 0≤oddWeightSum (z i) (N i) := by
        unfold oddWeightSum
        exact sum_nonneg fun a _ => weight_nonneg (by linarith) a
      exact div_le_self (div_nonneg ho (le_trans zero_le_one (maximumMass_one_le _ hNi))) (by linarith)
  have hd : Tendsto (fun i => 1-x i/(z i/2)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hy
  have hnum : Tendsto (fun i => 1-x i) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hx
  constructor
  · have hh := hd.inv₀ (by norm_num : (1:ℝ)≠0)
    apply (show Tendsto (fun i => (1-x i/(z i/2))⁻¹) l (𝓝 1) by simpa using hh).congr'
    filter_upwards [hz,hN] with i hzi hNi
    exact (supercritical_ratios hzi hNi).1.symm
  · have hh := hnum.div hd (by norm_num : (1:ℝ)≠0)
    change Tendsto (fun i => (1-x i)/(1-x i/(z i/2))) l (𝓝 ((1:ℝ)/1)) at hh
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hz,hN] with i hzi hNi
    exact (supercritical_ratios hzi hNi).2.symm

end
end Kucheriaviy
