module
public import problems.kucheriaviy_log_density.lean.PrimeSelection
public import problems.kucheriaviy_log_density.lean.SubcriticalCutoff
public import problems.kucheriaviy_log_density.lean.LocalNormalScale
@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter Topology WeightedSperner

/-- Finite, distinct selected primes/integers have square reciprocal sum
bounded by the summable p-series, uniformly in the cutoff. -/
theorem selectedRatio_square_sum {d : ℕ} (p : Fin d → ℕ)
    (hp : Function.Injective p) (z : ℝ) :
    ∑ i, (selectedRatio z p i)^2 ≤ primeSquareConstant*z^2 := by
  classical
  have hs : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  have he : ∑ i, ((p i:ℝ)^2)⁻¹ = ∑ n ∈ univ.image p, ((n:ℝ)^2)⁻¹ := by
    rw [sum_image (fun x _ y _ h => hp h)]
  have hb : ∑ n ∈ univ.image p, ((n:ℝ)^2)⁻¹ ≤ primeSquareConstant :=
    hs.sum_le_tsum _ (fun n _ => by positivity)
  unfold selectedRatio
  calc
    _ = z^2*(∑ i, ((p i:ℝ)^2)⁻¹) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_pow,div_eq_mul_inv]
    _ ≤ z^2*primeSquareConstant := mul_le_mul_of_nonneg_left (he.trans_le hb) (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- Direct consequence of the two-sided Rosser–Schoenfeld estimate. -/
theorem oddPrime_recip_error (rs : RosserSchoenfeldBounds) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 319 ≤ Y →
      |primeRecip Y-1/2-Real.log (Real.log Y)| ≤ C := by
  obtain ⟨B,hB⟩ := rs.reciprocal
  let C := |B-1/2| + 1/(2*(Real.log 319)^2)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Y hY
  have hrew : primeRecip Y-1/2-Real.log (Real.log Y) =
      (primeRecip Y-(Real.log (Real.log Y)+B)) + (B-1/2) := by ring
  rw [hrew]
  have hlog : Real.log 319 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlog0 : 0 < Real.log 319 := Real.log_pos (by norm_num)
  have hterm : 1/(2*(Real.log Y)^2) ≤ 1/(2*(Real.log 319)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h := pow_le_pow_left₀ hlog0.le hlog 2
    linarith
  calc _ ≤ |primeRecip Y-(Real.log (Real.log Y)+B)|+|B-1/2| := abs_add_le _ _
    _ ≤ C := by dsimp [C]; linarith [hB Y hY]

/-- Canonical small odd-prime distribution for the subcritical asymptotic. -/
def subcriticalDim (N : ℕ) : ℕ := oddPrimeCount (dyadicSmallCutoff N)
def subcriticalQ (z : ℕ → ℝ) (N : ℕ) : Fin (subcriticalDim N) → ℝ :=
  selectedRatio (z N) (oddPrimeAt (dyadicSmallCutoff N))
def subcriticalMean (z : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i,subcriticalQ z N i
def subcriticalSigma (z : ℕ → ℝ) (N : ℕ) : ℝ := Real.sqrt (z N*logLogN N)

theorem subcriticalQ_squares (z : ℕ → ℝ) (N : ℕ) :
    ∑ i,(subcriticalQ z N i)^2 ≤ primeSquareConstant*(z N)^2 :=
  selectedRatio_square_sum _ (oddPrimeAt_injective _) _

theorem subcriticalQ_squareBound (z : ℕ → ℝ) (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N ≤ 2) :
    ∃ B : ℝ, ∀ N, ∑ i,(subcriticalQ z N i)^2 ≤ B := by
  refine ⟨4*primeSquareConstant,?_⟩
  intro N
  calc _ ≤ primeSquareConstant*(z N)^2 := subcriticalQ_squares z N
    _ ≤ primeSquareConstant*2^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hz N).le (hz2 N) 2) primeSquareConstant_nonneg
    _ = _ := by ring

theorem subcriticalQ_bounds (z : ℕ → ℝ) (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N ≤ 2)
    (N : ℕ) (i : Fin (subcriticalDim N)) :
    0 < subcriticalQ z N i ∧ subcriticalQ z N i ≤ 2/3 :=
  oddPrimeRatio_bounds (hz N) (hz2 N) _ i

theorem oddPrime_cutoff_recip_ratio (rs : RosserSchoenfeldBounds) :
    Tendsto (fun N => (primeRecip (dyadicSmallCutoff N)-1/2)/logLogN N) atTop (𝓝 1) := by
  obtain ⟨C,hC,hCE⟩ := oddPrime_recip_error rs
  let U : ℕ → ℝ := fun N => primeRecip (dyadicSmallCutoff N)-1/2
  let V : ℕ → ℝ := fun N => Real.log (Real.log (dyadicSmallCutoff N:ℝ))
  have hTp : ∀ᶠ N in atTop, 0 < logLogN N :=
    (tendsto_atTop.1 logLogN_atTop 1).mono fun _ h => zero_lt_one.trans_le h
  have hE : Tendsto (fun N => (U N-V N)/logLogN N) atTop (𝓝 0) := by
    have hCt : Tendsto (fun N => C*(logLogN N)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp logLogN_atTop).const_mul C
    apply squeeze_zero_norm' _ hCt
    filter_upwards [(tendsto_atTop.1 dyadicSmallCutoff_atTop) 319,hTp] with N hYN hTN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hTN, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hCE (dyadicSmallCutoff N:ℝ) (by exact_mod_cast hYN)) (by positivity)
  have h := hE.add logLog_cutoff_ratio
  rw [zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun N => by dsimp [U,V]; ring

theorem subcriticalMean_ratio (rs : RosserSchoenfeldBounds) (z : ℕ → ℝ)
    (hz : ∀ᶠ N in atTop, 0 < z N) :
    Tendsto (fun N => subcriticalMean z N/(z N*logLogN N)) atTop (𝓝 1) := by
  apply (oddPrime_cutoff_recip_ratio rs).congr'
  filter_upwards [hz,(tendsto_atTop.1 dyadicSmallCutoff_atTop) 2,
    (tendsto_atTop.1 logLogN_atTop) 1] with N hzN hYN hTN
  have hT0 := (zero_lt_one.trans_le hTN).ne'
  unfold subcriticalMean subcriticalQ subcriticalDim
  rw [oddPrime_mean_eq hYN]
  field_simp [hzN.ne',hT0]

theorem subcriticalMean_atTop (rs : RosserSchoenfeldBounds) (z : ℕ → ℝ)
    (hz : ∀ᶠ N in atTop, 0 < z N)
    (hZT : Tendsto (fun N => z N*logLogN N) atTop atTop) :
    Tendsto (subcriticalMean z) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  have hrat : ∀ᶠ N in atTop, (1/2:ℝ) < subcriticalMean z N/(z N*logLogN N) :=
    (tendsto_order.1 (subcriticalMean_ratio rs z hz)).1 _ (by norm_num)
  have hZ : ∀ᶠ N in atTop, max 1 (2*A) ≤ z N*logLogN N := (tendsto_atTop.1 hZT) _
  filter_upwards [hrat,hZ] with N hratN hZN
  have hzP : 0 < z N*logLogN N := zero_lt_one.trans_le ((le_max_left _ _).trans hZN)
  have h := (lt_div_iff₀ hzP).1 hratN
  have hA := (le_max_right (1:ℝ) (2*A)).trans hZN
  linarith

theorem subcriticalSigma_atTop (z : ℕ → ℝ)
    (hZT : Tendsto (fun N => z N*logLogN N) atTop atTop) :
    Tendsto (subcriticalSigma z) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp hZT

/-- Actual selected-prime rank LLT at the original arithmetic scale, assuming
only the published Rosser–Schoenfeld and ordinary Poisson LLT premises. -/
theorem subcritical_localNormal (rs : RosserSchoenfeldBounds) (hLLT : PoissonLocalLimit)
    (z : ℕ → ℝ) (hz : ∀ N, 0 < z N) (hz2 : ∀ N, z N ≤ 2)
    (hZT : Tendsto (fun N => z N*logLogN N) atTop atTop) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ k : ℕ,
      |subcriticalSigma z N*normalizedRank (subcriticalQ z N) k-
        normalDensity (((k:ℝ)-subcriticalMean z N)/subcriticalSigma z N)| ≤ ε := by
  have hz' : ∀ᶠ N in atTop, 0 < z N := Eventually.of_forall hz
  have hμ := subcriticalMean_atTop rs z hz' hZT
  have hσ := (tendsto_atTop.1 (subcriticalSigma_atTop z hZT) 1).mono
    fun _ h => zero_lt_one.trans_le h
  have hRatio : Tendsto (fun N => (subcriticalMean z N)/(subcriticalSigma z N)^2) atTop (𝓝 1) := by
    apply (subcriticalMean_ratio rs z hz').congr'
    filter_upwards [(tendsto_atTop.1 hZT) 1] with N hN
    rw [subcriticalSigma,Real.sq_sqrt (zero_lt_one.trans_le hN).le]
  exact normalizedRank_localNormal_scaled hLLT subcriticalDim (subcriticalQ z)
    (fun N i => (subcriticalQ_bounds z hz hz2 N i).1.le)
    (fun N i => (subcriticalQ_bounds z hz hz2 N i).2)
    hμ (subcriticalQ_squareBound z hz hz2) (subcriticalSigma z) hσ hRatio

end
end Kucheriaviy
