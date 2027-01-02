module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace FejesCap

/-- A monotone function on the closed unit interval has nonnegative derivative at
each interior point (including points where the totalized derivative is zero). -/
theorem monotone_deriv_nonneg (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ deriv g x := by
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  rw [← derivWithin_of_mem_nhds hn]
  exact hg.derivWithin_nonneg

theorem monotone_weight_integrable (g b : ℝ → ℝ)
    (hg : MonotoneOn g (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    IntervalIntegrable (fun x ↦ b x * g x) volume 0 1 := by
  have hgu : MonotoneOn g (uIcc 0 1) := by simpa [uIcc_of_le zero_le_one] using hg
  exact hgu.intervalIntegrable.continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hb)

theorem monotone_deriv_weight_integrable (g b : ℝ → ℝ)
    (hg : MonotoneOn g (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) :
    IntervalIntegrable (fun x ↦ b x * deriv g x) volume 0 1 := by
  have hgu : MonotoneOn g (uIcc 0 1) := by simpa [uIcc_of_le zero_le_one] using hg
  exact hgu.intervalIntegrable_deriv.continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hb)

/-- Weighted one-sided integration by parts for a possibly discontinuous monotone
slope. The inequality, rather than equality, retains possible jump and singular
variation. It follows internally from Mathlib's monotone derivative integral bound. -/
theorem weighted_monotone_deriv_bound (g b : ℝ → ℝ) (H : ℝ)
    (hg : MonotoneOn g (Icc 0 1))
    (hgn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (hgu : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ H)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ b x)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ b x)
    (hbc : ContinuousOn (deriv b) (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, b x * deriv g x) ≤
      b 1 * H - ∫ x in (0 : ℝ)..1, deriv b x * g x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by norm_num))
  have hH0 : 0 ≤ H := le_trans (hgn 0 (by norm_num)) (hgu 0 (by norm_num))
  let F : ℝ → ℝ := fun x ↦ b x * g x + H * C * x
  have hFm : MonotoneOn F (Icc 0 1) := by
    intro x hx y hy hxy
    have hL := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hbd hC hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hL
    have hL' := (abs_le.mp hL).1
    have hgxy := hg hx hy hxy
    have h₁ : 0 ≤ b y * (g y - g x) := mul_nonneg (hb y hy) (sub_nonneg.mpr hgxy)
    have h₂ : -(C * (y - x)) * g x ≤ (b y - b x) * g x :=
      mul_le_mul_of_nonneg_right hL' (hgn x hx)
    have h₃ : C * (y - x) * g x ≤ C * (y - x) * H :=
      mul_le_mul_of_nonneg_left (hgu x hx) (mul_nonneg hC0 (sub_nonneg.mpr hxy))
    change b x * g x + H * C * x ≤ b y * g y + H * C * y
    nlinarith
  have hFu : MonotoneOn F (uIcc 0 1) := by simpa [uIcc_of_le zero_le_one] using hFm
  have hFle := hFu.intervalIntegral_deriv_mem_uIcc
  have hFmon : F 0 ≤ F 1 := hFm (by norm_num) (by norm_num) zero_le_one
  rw [uIcc_of_le (sub_nonneg.mpr hFmon)] at hFle
  have hFc : (∫ x in (0 : ℝ)..1, deriv F x) ≤ F 1 - F 0 := hFle.2
  have hbcont : ContinuousOn b (Icc 0 1) :=
    fun x hx ↦ (hbd x hx).continuousAt.continuousWithinAt
  have hi₁ := monotone_deriv_weight_integrable g b hg hbcont
  have hi₂ := monotone_weight_integrable g (deriv b) hg hbc
  have hi₃ : IntervalIntegrable (fun _ : ℝ ↦ H*C) volume 0 1 := intervalIntegrable_const
  have hFd : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      deriv F x = b x * deriv g x + deriv b x * g x + H*C := by
    filter_upwards [hg.ae_differentiableWithinAt_of_mem, volume.ae_ne (1 : ℝ)] with x hx hx1 hxi
    rw [uIoc_of_le zero_le_one] at hxi
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hxi.1.le, hxi.2⟩
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
      mem_of_superset (Ioo_mem_nhds hxi.1 (lt_of_le_of_ne hxi.2 hx1)) Ioo_subset_Icc_self
    have hgd := (hx hx').differentiableAt hn
    have hf := ((hbd x hx').hasDerivAt.mul hgd.hasDerivAt).add
      ((hasDerivAt_id x).const_mul (H*C))
    change deriv F x = _
    rw [show deriv F x = deriv b x * g x + b x * deriv g x + H*C * 1 from hf.deriv]
    ring
  have hFe : (∫ x in (0 : ℝ)..1, deriv F x) =
      (∫ x in (0 : ℝ)..1, b x * deriv g x) +
      (∫ x in (0 : ℝ)..1, deriv b x * g x) + H*C := by
    calc
      _ = ∫ x in (0 : ℝ)..1, b x * deriv g x + deriv b x * g x + H*C :=
        intervalIntegral.integral_congr_ae hFd
      _ = _ := by
        rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
          intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const]
        simp
  rw [hFe] at hFc
  have he₁ := mul_le_mul_of_nonneg_left (hgu 1 (by norm_num)) (hb 1 (by norm_num))
  have he₀ := mul_nonneg (hb 0 (by norm_num)) (hgn 0 (by norm_num))
  dsimp [F] at hFc
  nlinarith

end FejesCap
