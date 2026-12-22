module

public import problems.truncated_hilbert_variation.lean.Bump

/-!
# The Hilbert transform of a rescaled bump

The Hilbert transform is defined as a principal value.  Away from the support it is an absolutely
convergent integral, and orthogonality to polynomials makes it exponentially small for the bumps
of the previous file.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Interval Topology ENNReal

namespace TruncatedHilbert

/-- The Hilbert transform `(1 / π) p.v. ∫ f y / (x - y) dy`. -/
noncomputable def hilbert (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / π * limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ y in {y | ε < |x - y|}, f y / (x - y)

/-- Outside the support the principal value is an ordinary integral. -/
lemma hilbert_eq_integral {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport f) :
    hilbert f x = 1 / π * ∫ y, f y / (x - y) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
  have hev : (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, f y / (x - y)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => ∫ y, f y / (x - y) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with ε hε
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have hy' : |x - y| ≤ ε := not_lt.1 hy
    have : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact hy'.trans_lt hε
    rw [image_eq_zero_of_notMem_tsupport (hball this), zero_div]
  rw [hilbert, (tendsto_const_nhds.congr' hev.symm).limUnder_eq]

/-- The bump moved to the interval `[x₀ - ρ, x₀ + ρ]`. -/
noncomputable def bumpAt (m : ℕ) (x₀ ρ y : ℝ) : ℝ := bump m ((y - x₀) / ρ)

variable {m : ℕ} {x₀ ρ : ℝ}

lemma hasDerivAt_bumpAt (m : ℕ) (x₀ ρ y : ℝ) :
    HasDerivAt (bumpAt m x₀ ρ) (bump' m ((y - x₀) / ρ) / ρ) y := by
  have h := (hasDerivAt_bump m ((y - x₀) / ρ)).comp y
    (((hasDerivAt_id y).sub_const x₀).div_const ρ)
  exact h.congr_deriv (by ring)

lemma deriv_bumpAt (m : ℕ) (x₀ ρ : ℝ) :
    deriv (bumpAt m x₀ ρ) = fun y => bump' m ((y - x₀) / ρ) / ρ :=
  funext fun y => (hasDerivAt_bumpAt m x₀ ρ y).deriv

lemma contDiff_bumpAt (m : ℕ) (x₀ ρ : ℝ) : ContDiff ℝ 1 (bumpAt m x₀ ρ) := by
  rw [contDiff_one_iff_deriv, deriv_bumpAt]
  refine ⟨fun y => (hasDerivAt_bumpAt m x₀ ρ y).differentiableAt, ?_⟩
  have := continuous_bump' m
  fun_prop

lemma one_le_abs_div (hρ : 0 < ρ) {y : ℝ} (hy : y ∉ Icc (x₀ - ρ) (x₀ + ρ)) :
    1 ≤ |(y - x₀) / ρ| := by
  rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ, one_mul]
  by_contra h
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 h)
  exact hy ⟨by linarith, by linarith⟩

lemma tsupport_bumpAt_subset (hρ : 0 < ρ) :
    tsupport (bumpAt m x₀ ρ) ⊆ Icc (x₀ - ρ) (x₀ + ρ) :=
  closure_minimal (fun _ hy => by_contra fun h => hy (bump_eq_zero (one_le_abs_div hρ h)))
    isClosed_Icc

/-- An integral over the line of a rescaled function vanishing outside `[-1, 1]`. -/
lemma integral_rescale (hρ : 0 < ρ) {F : ℝ → ℝ} (hF : ∀ v, 1 ≤ |v| → F v = 0) :
    ∫ y, F ((y - x₀) / ρ) = ρ * ∫ v in (-1)..1, F v := by
  rw [integral_sub_right_eq_self (fun y => F (y / ρ)) x₀, Measure.integral_comp_div,
    abs_of_pos hρ, smul_eq_mul, intervalIntegral.integral_eq_integral_of_support_subset]
  intro v hv
  have : |v| < 1 := not_le.1 fun h => hv (hF v h)
  exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2.le⟩

/-- Cauchy–Schwarz on `[-1, 1]`, with a slightly larger constant. -/
lemma integral_abs_bump_le (m : ℕ) :
    ∫ v in (-1)..1, |bump m v| ≤ 3 / 2 * √(∫ v in (-1)..1, bump m v ^ 2) := by
  have hb := continuous_bump m
  set A := ∫ v in (-1)..1, bump m v ^ 2 with hA
  have hApos : 0 < A := lt_of_lt_of_le (by have := deg_pos m; positivity) (le_integral_bump_sq m)
  have hs : 0 < √A := sqrt_pos.2 hApos
  calc ∫ v in (-1)..1, |bump m v|
      ≤ ∫ v in (-1)..1, (√A / 2 + 1 / (2 * √A) * bump m v ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hb.abs.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun v _ => ?_
        have h : √A / 2 + 1 / (2 * √A) * |bump m v| ^ 2 - |bump m v| =
            1 / (2 * √A) * (√A - |bump m v|) ^ 2 := by field_simp; ring
        have : 0 ≤ 1 / (2 * √A) * (√A - |bump m v|) ^ 2 := by positivity
        rw [← sq_abs]; linarith
    _ = √A + 1 / (2 * √A) * A := by
        rw [intervalIntegral.integral_add (by simp)
          (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, ← hA]
        norm_num; ring
    _ = 3 / 2 * √A := by
        nth_rewrite 3 [← sq_sqrt hApos.le]
        field_simp; ring

/-- The Cauchy transform of the bump is exponentially small at distance one from `[-1, 1]`. -/
lemma abs_integral_bump_div_le (m : ℕ) {u : ℝ} (hu : 2 ≤ |u|) :
    |∫ v in (-1)..1, bump m v / (u - v)| ≤
      (1 / 2) ^ (2 * m + 1) * ∫ v in (-1)..1, |bump m v| := by
  have hb := continuous_bump m
  have hu0 : u ≠ 0 := abs_pos.1 (by linarith)
  have hd : ∀ v ∈ Icc (-1 : ℝ) 1, 1 ≤ |u - v| := fun v hv => by
    have := abs_sub_abs_le_abs_sub u v
    have : |v| ≤ 1 := abs_le.2 hv
    linarith
  have hne : ∀ v ∈ Icc (-1 : ℝ) 1, u - v ≠ 0 := fun v hv => abs_pos.1 (by linarith [hd v hv])
  have huIcc : [[(-1 : ℝ), 1]] = Icc (-1) 1 := uIcc_of_le (by norm_num)
  set N := 2 * m + 1 with hN
  have key : ∀ v ∈ Icc (-1 : ℝ) 1, bump m v / (u - v) =
      (∑ k ∈ Finset.range N, 1 / u ^ (k + 1) * (bump m v * v ^ k)) +
        bump m v * v ^ N / (u ^ N * (u - v)) := by
    intro v hv
    have h1 := hne v hv
    have hgeom : ∀ K : ℕ, 1 / (u - v) =
        (∑ k ∈ Finset.range K, 1 / u ^ (k + 1) * v ^ k) + v ^ K / (u ^ K * (u - v)) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih]; field_simp; ring
    rw [div_eq_mul_one_div, hgeom N, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  have hcont : ContinuousOn (fun v => bump m v * v ^ N / (u ^ N * (u - v))) [[(-1 : ℝ), 1]] := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    exact mul_ne_zero (pow_ne_zero _ hu0) (hne v (huIcc ▸ hv))
  have e1 : ∫ v in (-1)..1, bump m v / (u - v) =
      ∫ v in (-1)..1, bump m v * v ^ N / (u ^ N * (u - v)) := by
    rw [intervalIntegral.integral_congr (g := fun v =>
      (∑ k ∈ Finset.range N, 1 / u ^ (k + 1) * (bump m v * v ^ k)) +
        bump m v * v ^ N / (u ^ N * (u - v))) fun v hv => key v (huIcc ▸ hv),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        hcont.intervalIntegrable, intervalIntegral.integral_finsetSum
        fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _, Finset.sum_eq_zero, zero_add]
    intro k hk
    rw [intervalIntegral.integral_const_mul, integral_bump_mul_pow m (by
      have := Finset.mem_range.1 hk; omega), mul_zero]
  rw [e1, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num) hcont.abs.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun v hv => ?_
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow]
  have hv1 : |v| ≤ 1 := abs_le.2 hv
  have h2 : (2 : ℝ) ^ N ≤ |u| ^ N * |u - v| := by
    calc (2 : ℝ) ^ N = 2 ^ N * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; exact hd v hv
  calc |bump m v| * |v| ^ N / (|u| ^ N * |u - v|) ≤ |bump m v| * 1 / 2 ^ N := by
        gcongr; exact pow_le_one₀ (abs_nonneg _) hv1
    _ = (1 / 2) ^ N * |bump m v| := by rw [one_div, inv_pow]; ring

/-- The Hilbert transform of `bumpAt m x₀ ρ` at distance at least `2 ρ` from `x₀`. -/
lemma abs_hilbert_bumpAt_le (hρ : 0 < ρ) {x : ℝ} (hx : 2 * ρ ≤ |x - x₀|) :
    |hilbert (bumpAt m x₀ ρ) x| ≤
      (1 / 2) ^ (2 * m + 1) * √(∫ v in (-1)..1, bump m v ^ 2) := by
  have hx' : x ∉ tsupport (bumpAt m x₀ ρ) := fun h => by
    have h' := tsupport_bumpAt_subset hρ h
    have : |x - x₀| ≤ ρ := abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
    linarith
  set u := (x - x₀) / ρ with hu
  have hu2 : 2 ≤ |u| := by rwa [hu, abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
  have e : ∫ y, bumpAt m x₀ ρ y / (x - y) = ∫ v in (-1)..1, bump m v / (u - v) := by
    have h1 : ∀ y, bumpAt m x₀ ρ y / (x - y) =
        (fun v => bump m v / (u - v) / ρ) ((y - x₀) / ρ) := by
      intro y
      simp only [bumpAt, hu, div_div]
      congr 1; field_simp; ring
    rw [integral_congr_ae (Eventually.of_forall h1),
      integral_rescale (F := fun v => bump m v / (u - v) / ρ) hρ fun v hv => by
        simp [bump_eq_zero hv], intervalIntegral.integral_div]
    field_simp
  have h1 := abs_integral_bump_div_le m hu2
  have h2 := integral_abs_bump_le m
  have h3 : 1 / π * (3 / 2) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ pi_pos]; linarith [pi_gt_three]
  set S := √(∫ v in (-1)..1, bump m v ^ 2)
  rw [hilbert_eq_integral hx', e, abs_mul, abs_of_pos (by have := pi_pos; positivity)]
  calc 1 / π * |∫ v in (-1)..1, bump m v / (u - v)|
      ≤ 1 / π * ((1 / 2) ^ (2 * m + 1) * (3 / 2 * S)) := by
        have := pi_pos
        gcongr
        exact h1.trans (by gcongr)
    _ = (1 / π * (3 / 2)) * ((1 / 2) ^ (2 * m + 1) * S) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h3

end TruncatedHilbert
