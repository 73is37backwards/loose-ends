module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section

open Filter Topology Set
open scoped BigOperators

namespace GiniHardyLower

noncomputable def powerSum (r : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i : ℝ) + 1)^r

/-- The two endpoint derivative bounds on an interval of length one. -/
theorem pow_increment_bounds (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    (r+1)*x^r ≤ (x+1)^(r+1)-x^(r+1) ∧
      (x+1)^(r+1)-x^(r+1) ≤ (r+1)*(x+1)^r := by
  have hcont : Continuous fun y : ℝ => y^(r+1) := Real.continuous_rpow_const (by linarith)
  have hdiff : DifferentiableOn ℝ (fun y : ℝ => y^(r+1)) (Ioo x (x+1)) := by
    intro y hy
    exact (Real.hasDerivAt_rpow_const (x:=y) (p:=r+1) (Or.inr (by linarith))).differentiableAt.differentiableWithinAt
  obtain ⟨w, hw, hder⟩ := exists_deriv_eq_slope (fun y : ℝ => y^(r+1))
    (by linarith : x < x+1) hcont.continuousOn hdiff
  rw [(Real.hasDerivAt_rpow_const (x:=w) (p:=r+1) (Or.inr (by linarith))).deriv] at hder
  rw [show r+1-1=r by ring, show x+1-x=1 by ring, div_one] at hder
  have hl := Real.rpow_le_rpow hx hw.1.le hr.le
  have hu := Real.rpow_le_rpow (lt_of_le_of_lt hx hw.1).le hw.2.le hr.le
  rw [← hder]
  exact ⟨mul_le_mul_of_nonneg_left hl (by linarith),mul_le_mul_of_nonneg_left hu (by linarith)⟩

/-- Elementary comparison with the integrals of x^r, proved by telescoping the
mean value inequalities rather than importing a power-sum asymptotic. -/
theorem powerSum_bounds (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (n:ℝ)^(r+1) ≤ (r+1)*powerSum r n ∧
    (r+1)*powerSum r n ≤ ((n:ℝ)+1)^(r+1) := by
  induction n with
  | zero =>
    simp [powerSum, Real.zero_rpow (show r+1 ≠ 0 by linarith)]
  | succ n ih =>
    have hl := (pow_increment_bounds r (n:ℝ) hr (by positivity)).2
    have hu := (pow_increment_bounds r ((n:ℝ)+1) hr (by positivity)).1
    have hsum : powerSum r (n+1) = powerSum r n + ((n:ℝ)+1)^r := by
      simp only [powerSum, Finset.sum_range_succ]
    rw [hsum]
    simp only [Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2, hl, hu]

noncomputable def normalized (r : ℝ) (n : ℕ) : ℝ :=
  powerSum r (n+1) / ((n:ℝ)+1)^(r+1)

/-- Power-sum asymptotic, including nonintegral positive exponents. -/
theorem normalized_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (normalized r) atTop (𝓝 (1/(r+1))) := by
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNat1 : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.mpr (fun k => ?_)
    filter_upwards [tendsto_atTop.mp hNat k] with n hn
    linarith
  have hInv : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hNat1
  have hRatio : Tendsto (fun n : ℕ => ((n:ℝ)+1+1)/((n:ℝ)+1)) atTop (𝓝 1) := by
    have H := hInv.const_add (1:ℝ)
    convert H using 1
    · funext n
      field_simp
    · norm_num
  have hPow := hRatio.rpow_const (p:=r+1) (Or.inl one_ne_zero)
  have hUpper : Tendsto
      (fun n : ℕ => (((n:ℝ)+1+1)/((n:ℝ)+1))^(r+1)/(r+1)) atTop (𝓝 (1/(r+1))) := by
    simpa using hPow.div_const (r+1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
  · intro n
    unfold normalized
    have hp : 0 < ((n:ℝ)+1)^(r+1) := Real.rpow_pos_of_pos (by positivity) _
    have hL := (powerSum_bounds r hr (n+1)).1
    simp only [Nat.cast_add, Nat.cast_one] at hL
    apply (le_div_iff₀ hp).2
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by linarith : 0<r+1)).2 (by simpa [mul_comm] using hL)
  · intro n
    unfold normalized
    have hp : 0 < ((n:ℝ)+1)^(r+1) := Real.rpow_pos_of_pos (by positivity) _
    have hU := (powerSum_bounds r hr (n+1)).2
    simp only [Nat.cast_add, Nat.cast_one] at hU
    have hU' : powerSum r (n+1) ≤ ((n:ℝ)+1+1)^(r+1)/(r+1) :=
      (le_div_iff₀ (by linarith : 0<r+1)).2 (by simpa [mul_comm] using hU)
    calc
      powerSum r (n+1) / ((n:ℝ)+1)^(r+1) ≤
          (((n:ℝ)+1+1)^(r+1)/(r+1)) / ((n:ℝ)+1)^(r+1) :=
        div_le_div_of_nonneg_right hU' hp.le
      _ = (((n:ℝ)+1+1)/((n:ℝ)+1))^(r+1)/(r+1) := by
        rw [Real.div_rpow (by positivity) (by positivity)]
        ring

noncomputable def trialMean (u v : ℝ) (n : ℕ) : ℝ :=
  (powerSum u (n+1)/powerSum v (n+1))^(1/(v-u))

noncomputable def constant (u v : ℝ) : ℝ := ((v+1)/(u+1))^(1/(v-u))

private theorem powerSum_pos (r : ℝ) (n : ℕ) : 0 < powerSum r (n+1) := by
  unfold powerSum
  rw [Finset.sum_range_succ]
  have hn : 0 ≤ ∑ i ∈ Finset.range n, ((i:ℝ)+1)^r :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  exact add_pos_of_nonneg_of_pos hn (Real.rpow_pos_of_pos (by positivity) _)

/-- The harmonic test sequence has n-th mean asymptotic to C/n. -/
theorem scaled_trial_tendsto {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*trialMean u v n) atTop (𝓝 (constant u v)) := by
  have hv : 0 < v := lt_trans hu huv
  have hLimit := (normalized_tendsto u hu).div (normalized_tendsto v hv)
    (by positivity : 1/(v+1) ≠ 0)
  have hLimit2 := hLimit.rpow_const (p:=1/(v-u)) (Or.inl (by positivity))
  unfold constant
  convert hLimit2 using 1
  · funext n
    let w : ℝ := (n:ℝ)+1
    have hw : 0 < w := by dsimp [w]; positivity
    have hPu := powerSum_pos u n
    have hPv := powerSum_pos v n
    have hwU := Real.rpow_pos_of_pos hw (u+1)
    have hwV := Real.rpow_pos_of_pos hw (v+1)
    change w * ((powerSum u (n+1) / powerSum v (n+1))^(1/(v-u))) =
      ((powerSum u (n+1)/w^(u+1))/(powerSum v (n+1)/w^(v+1)))^(1/(v-u))
    have hFactor : (powerSum u (n+1)/w^(u+1))/(powerSum v (n+1)/w^(v+1)) =
        (powerSum u (n+1)/powerSum v (n+1))*w^(v-u) := by
      rw [show v-u=(v+1)-(u+1) by ring,Real.rpow_sub hw]
      field_simp [hwU.ne', hwV.ne', hPv.ne']
    rw [hFactor, Real.mul_rpow (div_nonneg hPu.le hPv.le) (Real.rpow_nonneg hw.le _),
      ← Real.rpow_mul hw.le, mul_one_div_cancel (sub_ne_zero.mpr huv.ne'), Real.rpow_one]
    ring
  · congr 2
    field_simp [show u+1≠0 by linarith, show v+1≠0 by linarith]

noncomputable def harmonic (i : ℕ) : ℝ := 1/((i:ℝ)+1)

/-- An inequality with any constant L for the harmonic test sequence alone
forces L ≥ C. Thus the finite Hardy inequality cannot improve on C. -/
theorem sharp_lower {u v L : ℝ} (hu : 0 < u) (huv : u < v)
    (bound : ∀ N : ℕ, ∑ i ∈ Finset.range N, trialMean u v i ≤
      L * ∑ i ∈ Finset.range N, harmonic i) : constant u v ≤ L := by
  by_contra! hL
  let d : ℝ := (L+constant u v)/2
  have hdL : L < d := by dsimp [d]; linarith
  have hdC : d < constant u v := by dsimp [d]; linarith
  have hEv := (scaled_trial_tendsto hu huv).eventually_const_lt hdC
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hEv
  have hterm {i : ℕ} (hi : N0 ≤ i) : d*harmonic i ≤ trialMean u v i := by
    unfold harmonic
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).2
    linarith [hN0 i hi]
  let T : ℝ := ∑ i ∈ Finset.range N0, harmonic i
  let M : ℝ := ∑ i ∈ Finset.range N0, trialMean u v i
  have htail (N : ℕ) (hN : N0 ≤ N) : d*(∑ i ∈ Finset.range N, harmonic i) - d*T ≤
      (∑ i ∈ Finset.range N, trialMean u v i) - M := by
    have hsum := Finset.sum_le_sum (s:=Finset.Ico N0 N) (fun i hi => hterm (Finset.mem_Ico.mp hi).1)
    rw [← Finset.mul_sum] at hsum
    have hx := Finset.sum_range_add_sum_Ico harmonic hN
    have hy := Finset.sum_range_add_sum_Ico (trialMean u v) hN
    dsimp [T,M]
    rw [← hx,← hy]
    nlinarith only [hsum]
  have hd : 0 < d-L := sub_pos.mpr hdL
  have Hdiv : Tendsto (fun N => ∑ i ∈ Finset.range N, harmonic i) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hLarge := tendsto_atTop.mp Hdiv ((d*T-M)/(d-L)+1)
  obtain ⟨N,hN0',hN⟩ := (eventually_ge_atTop N0 |>.and hLarge).exists
  have hBound := bound N
  have htail' := htail N hN0'
  have he : (d*T-M)/(d-L) < ∑ i ∈ Finset.range N, harmonic i := by linarith
  have hcontra := (div_lt_iff₀ hd).1 he
  nlinarith only [hcontra,hBound,htail']

end GiniHardyLower

