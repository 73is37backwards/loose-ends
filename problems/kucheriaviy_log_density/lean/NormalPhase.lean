module
public import problems.kucheriaviy_log_density.lean.RankConcentration
public import problems.kucheriaviy_log_density.lean.LocalNormalScale
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Filter Set Real MeasureTheory
open scoped Topology

theorem normalDensity_positive (x : ℝ) : 0 < normalDensity x := by
  unfold normalDensity
  positivity

theorem normalDensity_abs_bound (x : ℝ) : |normalDensity x| ≤ 1 := by
  rw [abs_of_nonneg (normalDensity_nonneg _)]
  exact normalDensity_le_one _

theorem normalDensity_cont : Continuous normalDensity := by
  unfold normalDensity
  fun_prop

theorem normalDensity_vanishTop : Tendsto normalDensity atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall fun x => ha.trans_le (normalDensity_nonneg x)
  · intro a ha
    let B := Real.sqrt (4/a)
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hBsq : B^2=4/a := Real.sq_sqrt (by positivity)
    filter_upwards [eventually_ge_atTop B] with x hx
    have hs : B^2 ≤ x^2 := by nlinarith
    calc
      _ ≤ (1+x^2/2)⁻¹ := normalDensity_tail x
      _ < a := by
        apply (inv_lt_iff_one_lt_mul₀ (by positivity)).2
        have hh : a*(4/a)=4 := by field_simp
        have hhh := mul_le_mul_of_nonneg_left (hBsq ▸ hs) ha.le
        nlinarith

theorem normalDensity_vanishBot : Tendsto normalDensity atBot (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall fun x => ha.trans_le (normalDensity_nonneg x)
  · intro a ha
    let B := Real.sqrt (4/a)
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hBsq : B^2=4/a := Real.sq_sqrt (by positivity)
    filter_upwards [eventually_le_atBot (-B)] with x hx
    have hs : B^2 ≤ x^2 := by nlinarith
    calc
      _ ≤ (1+x^2/2)⁻¹ := normalDensity_tail x
      _ < a := by
        apply (inv_lt_iff_one_lt_mul₀ (by positivity)).2
        have hh : a*(4/a)=4 := by field_simp
        have hhh := mul_le_mul_of_nonneg_left (hBsq ▸ hs) ha.le
        nlinarith

/-- The limit peak of the normal--exponential rank profile (reciprocal rate b). -/
def normalPeak (b : ℝ) : ℝ := sSup (Set.range (expKernel normalDensity b))

theorem normalPeak_bdd (b : ℝ) : BddAbove (Set.range (expKernel normalDensity b)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨x,rfl⟩
  exact le_trans (le_abs_self _) (expKernel_bounded normalDensity_cont normalDensity_abs_bound)

theorem normalPeak_attained (b : ℝ) :
    0 < normalPeak b ∧ ∃ x : ℝ, normalPeak b = expKernel normalDensity b x := by
  obtain ⟨x,hx,hmax⟩ := expKernel_has_peak normalDensity_cont normalDensity_abs_bound
    (fun x y => by simpa only [one_mul] using normalDensity_lipschitz x y)
    (show (0:ℝ)≤1 by norm_num) normalDensity_positive normalDensity_vanishTop normalDensity_vanishBot
  have he : normalPeak b=expKernel normalDensity b x := by
    unfold normalPeak
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨y,rfl⟩;exact hmax y))
      (le_csSup (normalPeak_bdd b) (Set.mem_range_self x))
  exact ⟨he ▸ hx,⟨x,he⟩⟩

theorem normalPeak_zero : normalPeak 0 = (Real.sqrt (2*Real.pi))⁻¹ := by
  unfold normalPeak
  have hmax : ∀ x, expKernel normalDensity 0 x ≤ normalDensity 0 := by
    intro x
    rw [expKernel_zero]
    unfold normalDensity
    rw [zero_pow (by norm_num : (2:ℕ)≠0),zero_div,neg_zero,exp_zero,mul_one]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
  have he : expKernel normalDensity 0 0 = normalDensity 0 := expKernel_zero _
  rw [show (Real.sqrt (2*Real.pi))⁻¹ = normalDensity 0 by simp [normalDensity]]
  exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨y,rfl⟩; exact hmax y))
    (he ▸ le_csSup (normalPeak_bdd 0) (Set.mem_range_self 0))

/-- The integer-indexed extension of a local normal limit. -/
theorem localNormal_extend_int (f : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ)
    (hσ : Tendsto σ atTop atTop)
    (hμσ : Tendsto (fun n => μ n/σ n) atTop atTop)
    (hLLT : ∀ ε>0, ∀ᶠ n in atTop, ∀ k : ℕ,
      |σ n*f n k-normalDensity (((k:ℝ)-μ n)/σ n)| ≤ ε) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |σ n*rankExtend (f n) k-normalDensity (((k:ℝ)-μ n)/σ n)| ≤ ε := by
  intro ε hε
  let B := Real.sqrt (2/ε)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B^2=2/ε := Real.sq_sqrt (by positivity)
  filter_upwards [hσ.eventually_ge_atTop 1,hμσ.eventually_ge_atTop B,hLLT ε hε]
    with n hnσ hnμσ hnLLT
  intro k
  by_cases hk : 0 ≤ k
  · have hcast : ((k.toNat : ℕ):ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    simpa [rankExtend,hk,hcast] using hnLLT k.toNat
  · rw [rankExtend_of_neg _ (lt_of_not_ge hk),mul_zero,zero_sub,abs_neg,
      abs_of_nonneg (normalDensity_nonneg _)]
    let y := ((k:ℝ)-μ n)/σ n
    have hσ0 : 0 < σ n := by linarith
    have hky : (k:ℝ) ≤ 0 := by exact_mod_cast le_of_lt (lt_of_not_ge hk)
    have hy : y ≤ -B := by
      change ((k:ℝ)-μ n)/σ n ≤ -B
      apply (div_le_iff₀ hσ0).2
      have hh := (le_div_iff₀ hσ0).mp hnμσ
      linarith
    have hs : B^2 ≤ y^2 := by nlinarith
    change normalDensity y ≤ ε
    calc
      _ ≤ (1+y^2/2)⁻¹ := normalDensity_tail y
      _ ≤ ε := by
        apply (inv_le_iff_one_le_mul₀ (by positivity)).2
        have hh : ε*(2/ε)=2 := by field_simp
        have hhh := mul_le_mul_of_nonneg_left (hBsq ▸ hs) hε.le
        nlinarith

/-- Finite or infinite λ, expressed by its reciprocal logarithmic-rate
limit b. All relevant rough-core shifts are robustly absorbed. -/
theorem moving_normal_peak (f : ℕ → ℕ → ℝ) (r μ σ η T : ℕ → ℝ)
    {C b : ℝ} (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n < 1)
    (hT : ∀ᶠ n in atTop, 1 ≤ T n)
    (hμT : ∀ᶠ n in atTop, μ n ≤ C*T n)
    (hσ : Tendsto σ atTop atTop)
    (hμσ : Tendsto (fun n => μ n/σ n) atTop atTop)
    (hη : Tendsto η atTop (𝓝 0))
    (hβ : Tendsto (fun n=>1/((-log (r n))*σ n)) atTop (𝓝 b))
    (hLLT : ∀ ε>0, ∀ᶠ n in atTop, ∀ k:ℕ,
      |σ n*f n k-normalDensity (((k:ℝ)-μ n)/σ n)|≤ε) :
    ∀ δ>0, (∀ᶠ n in atTop, ∀ k:ℕ, σ n*conv (f n) (geomPMF (r n)) k≤normalPeak b+δ) ∧
      ∃ D:ℝ, 0<D ∧ ∀ᶠ n in atTop, ∃ k:ℕ, (k:ℝ)≤D*T n ∧
        ∀ a:ℕ, (a:ℝ)≤η n*σ n → a≤k ∧ normalPeak b-δ≤
          σ n*conv (f n) (geomPMF (r n)) (k-a) := by
  have hLip : ∀ x y, |normalDensity x-normalDensity y| ≤ (1:ℝ)*|x-y| := by
    intro x y
    simpa only [one_mul] using normalDensity_lipschitz x y
  have hProf := moving_profile_uniform f normalDensity r μ σ normalDensity_cont
    normalDensity_abs_bound hLip (by norm_num : (0:ℝ)≤1) hr hσ hβ
    (localNormal_extend_int f μ σ hσ hμσ hLLT)
  exact moving_profile_peaks f (expKernel normalDensity b) r μ σ η T hC
    (by norm_num : (0:ℝ)≤1) (fun x y => expKernel_location_bound normalDensity_cont normalDensity_abs_bound hLip)
    (normalPeak_bdd b) hT hμT hσ hμσ hη hProf

end
end Kucheriaviy.WeightedSperner
