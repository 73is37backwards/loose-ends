module
public import problems.kucheriaviy_log_density.lean.PoissonLocalNormal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Filter Topology

/-- Uniform stability of the Gaussian profile under a dilation tending to one. -/
theorem normalDensity_dilation_uniform (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 1)) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ x : ℝ,
      |normalDensity (r N * x)-normalDensity x| ≤ ε := by
  intro ε hε
  let M := max 1 (Real.sqrt (16/ε))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMsq : 16/ε ≤ M^2 := by
    calc 16/ε = (Real.sqrt (16/ε))^2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ M^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  have hev : ∀ᶠ N in atTop, |r N-1| < min (1/2) (ε/M) := by
    have := (Metric.tendsto_nhds.1 hr) (min (1/2) (ε/M)) (lt_min (by norm_num) (by positivity))
    simpa [Real.dist_eq] using this
  filter_upwards [hev] with N hN x
  have hrmin : (1/2:ℝ) ≤ r N := by
    have h := abs_lt.mp (hN.trans_le (min_le_left _ _))
    linarith
  by_cases hx : |x| ≤ M
  · have hh := normalDensity_lipschitz (r N*x) x
    have hdiff : r N*x-x = (r N-1)*x := by ring
    rw [hdiff, abs_mul] at hh
    calc _ ≤ |r N-1| * |x| := hh
      _ ≤ (ε/M)*M := mul_le_mul (hN.le.trans (min_le_right _ _)) hx (abs_nonneg _) (by positivity)
      _ = ε := by field_simp
  · have hx' : M < |x| := lt_of_not_ge hx
    have hxsq : M^2 ≤ x^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hM.le hx'.le 2
    have hrx : x^2/4 ≤ (r N*x)^2 := by
      rw [mul_pow]
      have h := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hrmin 2) (sq_nonneg x)
      nlinarith
    have htail (u : ℝ) (hu : 2/ε ≤ u^2/2) : normalDensity u ≤ ε/2 := by
      calc _ ≤ (1+u^2/2)⁻¹ := normalDensity_tail _
        _ ≤ (2/ε)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = ε/2 := inv_div _ _
    have h16 : 16/ε = 8*(2/ε) := by ring
    rw [h16] at hMsq
    have hu := htail (r N*x) (by linarith)
    have hv := htail x (by linarith [show 0≤2/ε by positivity])
    have h₁ := normalDensity_nonneg (r N*x)
    have h₂ := normalDensity_nonneg x
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Change a local Gaussian scale by an asymptotically unit factor. -/
theorem localNormal_changeScale
    (f : ℕ → ℕ → ℝ) (μ s σ : ℕ → ℝ)
    (hs : ∀ᶠ N in atTop, 0 < s N) (hσ : ∀ᶠ N in atTop, 0 < σ N)
    (hr : Tendsto (fun N => σ N / s N) atTop (𝓝 1))
    (hLocal : ∀ ε > 0, ∀ᶠ N in atTop, ∀ k : ℕ,
      |s N*f N k-normalDensity (((k:ℝ)-μ N)/s N)| ≤ ε) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ k : ℕ,
      |σ N*f N k-normalDensity (((k:ℝ)-μ N)/σ N)| ≤ ε := by
  intro ε hε
  have hr' : Tendsto (fun N => s N / σ N) atTop (𝓝 1) := by
    have hi := hr.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [inv_div] using hi
  have hratio : ∀ᶠ N in atTop, |σ N/s N-1| < min 1 (ε/4) := by
    have := (Metric.tendsto_nhds.1 hr) (min 1 (ε/4)) (lt_min zero_lt_one (by positivity))
    simpa [Real.dist_eq] using this
  filter_upwards [hs,hσ,hratio,hLocal (ε/4) (by positivity),
    normalDensity_dilation_uniform _ hr' (ε/4) (by positivity)] with N hsp hσp hrat hL hD k
  let x := (((k:ℝ)-μ N)/s N)
  have hrpos : 0 < σ N/s N := div_pos hσp hsp
  have hrle : σ N/s N ≤ 2 := by
    have h := abs_lt.mp (hrat.trans_le (min_le_left _ _))
    linarith
  have hscale : σ N * f N k = (σ N/s N)*(s N*f N k) := by field_simp [hsp.ne']
  have hx : (((k:ℝ)-μ N)/σ N) = (s N/σ N)*x := by
    dsimp [x]
    field_simp [hsp.ne',hσp.ne']
  have h₁ : |(σ N/s N)*(s N*f N k-normalDensity x)| ≤ 2*(ε/4) := by
    rw [abs_mul, abs_of_pos hrpos]
    exact mul_le_mul hrle (hL k) (abs_nonneg _) (by norm_num)
  have h₂ : |(σ N/s N-1)*normalDensity x| ≤ ε/4 := by
    rw [abs_mul, abs_of_nonneg (normalDensity_nonneg _)]
    calc _ ≤ (ε/4)*1 := by
            exact mul_le_mul (hrat.le.trans (min_le_right _ _))
              (normalDensity_le_one _) (normalDensity_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h₃ : |normalDensity x-normalDensity ((s N/σ N)*x)| ≤ ε/4 := by
    rw [abs_sub_comm]
    exact hD x
  rw [hscale,hx]
  have hdecomp :
      (σ N/s N)*(s N*f N k)-normalDensity ((s N/σ N)*x) =
      (σ N/s N)*(s N*f N k-normalDensity x) +
        ((σ N/s N-1)*normalDensity x + (normalDensity x-normalDensity ((s N/σ N)*x))) := by ring
  rw [hdecomp]
  calc _ ≤ |(σ N/s N)*(s N*f N k-normalDensity x)| +
      |(σ N/s N-1)*normalDensity x+(normalDensity x-normalDensity ((s N/σ N)*x))| := abs_add_le _ _
    _ ≤ 2*(ε/4)+(|(σ N/s N-1)*normalDensity x|+
        |normalDensity x-normalDensity ((s N/σ N)*x)|) :=
          add_le_add h₁ (abs_add_le _ _)
    _ ≤ 2*(ε/4)+(ε/4+ε/4) := add_le_add le_rfl (add_le_add h₂ h₃)
    _ = ε := by ring

/-- The arithmetic scale σ² can replace the Poisson parameter as soon as their ratio tends to one. -/
theorem normalizedRank_localNormal_scaled (hLLT : PoissonLocalLimit)
    (d : ℕ → ℕ) (q : ∀ N, Fin (d N) → ℝ)
    (hq0 : ∀ N i, 0 ≤ q N i) (hq2 : ∀ N i, q N i ≤ 2/3)
    (hμ : Tendsto (fun N => ∑ i,q N i) atTop atTop)
    (hsquares : ∃ B : ℝ, ∀ N, ∑ i,(q N i)^2 ≤ B)
    (σ : ℕ → ℝ) (hσ : ∀ᶠ N in atTop, 0 < σ N)
    (hRatio : Tendsto (fun N => (∑ i,q N i)/(σ N)^2) atTop (𝓝 1)) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ k : ℕ,
      |σ N*normalizedRank (q N) k-
        normalDensity (((k:ℝ)-(∑ i,q N i))/σ N)| ≤ ε := by
  let μ : ℕ → ℝ := fun N => ∑ i,q N i
  let s : ℕ → ℝ := fun N => Real.sqrt (μ N)
  have hμp : ∀ᶠ N in atTop, 0 < μ N := (tendsto_atTop.1 hμ 1).mono fun _ h => zero_lt_one.trans_le h
  have hs : ∀ᶠ N in atTop, 0 < s N := hμp.mono fun _ h => Real.sqrt_pos.2 h
  have hrt : Tendsto (fun N => s N / σ N) atTop (𝓝 1) := by
    have h := ContinuousAt.tendsto Real.continuous_sqrt.continuousAt
      |>.comp hRatio
    rw [Real.sqrt_one] at h
    apply h.congr'
    filter_upwards [hσ,hμp] with N hσN hμN
    change Real.sqrt (μ N/(σ N)^2) = s N/σ N
    rw [Real.sqrt_div hμN.le, Real.sqrt_sq hσN.le]
  have hr : Tendsto (fun N => σ N / s N) atTop (𝓝 1) := by
    simpa [inv_div] using hrt.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  exact localNormal_changeScale (fun N => normalizedRank (q N)) μ s σ hs hσ hr
    (normalizedRank_localNormal hLLT d q hq0 hq2 hμ hsquares)

end
end Kucheriaviy.WeightedSperner
