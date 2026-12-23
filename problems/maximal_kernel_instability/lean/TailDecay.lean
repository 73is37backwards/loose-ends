module

public import problems.maximal_kernel_instability.lean.KernelNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

set_option warningAsError true

open Filter MeasureTheory Topology
namespace KernelInstability

private theorem const_Icc_integrable (a b c : ℝ) :
    Integrable (Set.indicator (Set.Icc a b) (fun _ => c)) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private theorem const_Icc_integral (a b c : ℝ) (hab : a ≤ b) :
    (∫ y : ℝ, Set.indicator (Set.Icc a b) (fun _ => c) y) = (b-a)*c := by
  rw [integral_indicator_const c measurableSet_Icc]
  simp [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The normalized radial kernel is bounded by the mass of its central interval. -/
theorem radial_bound_pos {K : ℝ → ℝ} (hK : RadialKernel K) (a : ℝ) (ha : 0 < a) :
    (2*a)*K a ≤ 1 := by
  have h := integral_mono_ae (const_Icc_integrable (-a) a (K a)) hK.integrable ?_
  · rwa [const_Icc_integral (-a) a (K a) (by linarith), hK.mass, sub_neg_eq_add, ← two_mul] at h
  · filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with y hy
    by_cases hym : y ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hym]
      have hypos : 0 < |y| := abs_pos.mpr hy
      have hyle : |y| ≤ a := abs_le.mpr hym
      have habs : K |y| = K y := by
        by_cases hyn : 0 ≤ y
        · rw [abs_of_nonneg hyn]
        · rw [abs_of_neg (lt_of_not_ge hyn), hK.even]
      exact (hK.antitonePos _ _ hypos hyle).trans_eq habs
    · rw [Set.indicator_of_notMem hym]
      exact hK.nonnegative y

theorem radial_pointwise {K : ℝ → ℝ} (hK : RadialKernel K) (y : ℝ) (hy : y ≠ 0) :
    K y ≤ 1/(2*|y|) := by
  have hp := radial_bound_pos hK |y| (abs_pos.mpr hy)
  have habs : K |y| = K y := by
    by_cases hyn : 0 ≤ y
    · rw [abs_of_nonneg hyn]
    · rw [abs_of_neg (lt_of_not_ge hyn), hK.even]
  rw [habs] at hp
  apply (le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr hy))).mpr
  simpa [mul_comm] using hp

/-- One uniform spatial decay estimate controls all positive scales. -/
theorem avg_tail_le {K : ℝ → ℝ} (hK : RadialKernel K) (f : ℝ → ℝ)
    (x r M T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hcompact : ∀ y, T < |y| → f y = 0) (hx : T < |x|) :
    Avg K f x r ≤ M*T/(|x|-T) := by
  let a := (x-T)/r
  let b := (x+T)/r
  let c := M*r/(2*(|x|-T))
  have hab : a ≤ b := by dsimp [a,b]; gcongr; linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hden : 0 < |x|-T := sub_pos.mpr hx
  have h := integral_mono (integrable_average_integrand K f x r M hK.integrable hf hbound)
      (const_Icc_integrable a b c) ?_
  · change Avg K f x r ≤ _ at h
    rw [const_Icc_integral a b c hab] at h
    refine h.trans_eq ?_
    dsimp [a,b,c]
    field_simp [hr.ne', hden.ne']
    ring
  · intro y
    by_cases hym : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hym]
      have hleft := (div_le_iff₀ hr).mp hym.1
      have hright := (le_div_iff₀ hr).mp hym.2
      have hxy : |x-r*y| ≤ T := abs_le.mpr (by constructor <;> nlinarith)
      have htri : |x| ≤ |x-r*y|+r*|y| := by
        have hh := abs_add_le (x-r*y) (r*y)
        rw [sub_add_cancel, abs_mul, abs_of_pos hr] at hh
        exact hh
      have hy : y ≠ 0 := by
        intro hy0
        simp [hy0] at hxy
        linarith
      have hypos := abs_pos.mpr hy
      have hh : |x|-T ≤ r*|y| := by linarith
      have hKdecay : K y ≤ r/(2*(|x|-T)) := by
        refine (radial_pointwise hK y hy).trans ?_
        apply (div_le_div_iff₀ (mul_pos (by norm_num) hypos) (mul_pos (by norm_num) hden)).mpr
        nlinarith
      have hfbound : f (x-r*y) ≤ M := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hbound (x-r*y)
      calc
        K y * f (x-r*y) ≤ K y * M := mul_le_mul_of_nonneg_left hfbound (hK.nonnegative y)
        _ ≤ (r/(2*(|x|-T))) * M := mul_le_mul_of_nonneg_right hKdecay hM
        _ = c := by dsimp [c]; ring
    · rw [Set.indicator_of_notMem hym]
      have hxy : T < |x-r*y| := by
        by_contra! hle
        apply hym
        have hh := abs_le.mp hle
        constructor
        · apply (div_le_iff₀ hr).mpr
          nlinarith [hh.2]
        · apply (le_div_iff₀ hr).mpr
          nlinarith [hh.1]
      change K y * f (x-r*y) ≤ 0
      rw [hcompact _ hxy, mul_zero]

theorem maximal_tail_le {K : ℝ → ℝ} (hK : RadialKernel K) (f : ℝ → ℝ)
    (x M T : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hcompact : ∀ y, T < |y| → f y = 0) (hx : T < |x|) :
    0 ≤ Maximal K f x ∧ Maximal K f x ≤ M*T/(|x|-T) := by
  constructor
  · exact (avg_nonneg K f x 1 hK.nonnegative hf0).trans
      (le_posSup _ M (fun r _ => avg_le K f x r M hK.integrable hK.mass hK.nonnegative hf hbound hf0) 1 zero_lt_one)
  · apply posSup_le
    exact fun r hr => avg_tail_le hK f x r M T hr hT hM hf hbound hf0 hcompact hx

theorem maximal_tail_threshold {K : ℝ → ℝ} (hK : RadialKernel K) (f : ℝ → ℝ)
    (M T ε : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) (hε : 0 < ε)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hcompact : ∀ y, T < |y| → f y = 0) :
    ∃ R > T, ∀ x, R < |x| → 0 ≤ Maximal K f x ∧ Maximal K f x < ε := by
  refine ⟨T+M*T/ε+1, ?_, ?_⟩
  · have hh : 0 ≤ M*T/ε := by positivity
    linarith
  · intro x hx
    have hh : 0 ≤ M*T/ε := by positivity
    have hxT : T < |x| := by linarith
    obtain ⟨hpos,hle⟩ := maximal_tail_le hK f x M T hT hM hf hbound hf0 hcompact hxT
    refine ⟨hpos, hle.trans_lt ?_⟩
    apply (div_lt_iff₀ (sub_pos.mpr hxT)).mpr
    have h1 : M*T/ε < |x|-T := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    nlinarith

/-- The maximal convolution tends to zero at positive spatial infinity. -/
theorem maximal_atTop_zero {K : ℝ → ℝ} (hK : RadialKernel K) (f : ℝ → ℝ)
    (M T : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hcompact : ∀ y, T < |y| → f y = 0) :
    Tendsto (Maximal K f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨R, hR, h⟩ := maximal_tail_threshold hK f M T ε hT hM hε hf hbound hf0 hcompact
  filter_upwards [eventually_gt_atTop R] with x hx
  obtain ⟨hpos, hsmall⟩ := h x (hx.trans_le (le_abs_self x))
  simpa [Real.dist_eq, abs_of_nonneg hpos] using hsmall

/-- The maximal convolution tends to zero at negative spatial infinity. -/
theorem maximal_atBot_zero {K : ℝ → ℝ} (hK : RadialKernel K) (f : ℝ → ℝ)
    (M T : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) (hf0 : ∀ y, 0 ≤ f y)
    (hcompact : ∀ y, T < |y| → f y = 0) :
    Tendsto (Maximal K f) atBot (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨R, hR, h⟩ := maximal_tail_threshold hK f M T ε hT hM hε hf hbound hf0 hcompact
  filter_upwards [eventually_lt_atBot (-R)] with x hx
  have hRx : R < -x := by linarith
  obtain ⟨hpos, hsmall⟩ := h x (hRx.trans_le (neg_le_abs x))
  simpa [Real.dist_eq, abs_of_nonneg hpos] using hsmall


end KernelInstability
