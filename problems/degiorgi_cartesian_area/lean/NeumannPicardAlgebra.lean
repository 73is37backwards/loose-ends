module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Tactic

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

/-- Finite (L^p) norm; all its uses below are accompanied by a `MemLp` hypothesis. -/
noncomputable def lpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (p : ℝ≥0∞) (f : α → E) : ℝ :=
  (eLpNorm f p μ).toReal

theorem lpNorm_nonneg {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (p : ℝ≥0∞) (f : α → E) : 0 ≤ lpNorm μ p f :=
  ENNReal.toReal_nonneg

section

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ : Measure α} {p : ℝ≥0∞}

theorem lpNorm_add_le {f g : α → E} (hp : 1 ≤ p) (hf : MemLp f p μ)
    (hg : MemLp g p μ) :
    lpNorm μ p (f + g) ≤ lpNorm μ p f + lpNorm μ p g := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  unfold lpNorm
  rw [← Lp.norm_toLp (f + g) (hf.add hg), hf.toLp_add hg,
    ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact norm_add_le _ _

theorem lpNorm_sub_le {f g : α → E} (hp : 1 ≤ p) (hf : MemLp f p μ)
    (hg : MemLp g p μ) :
    lpNorm μ p (f - g) ≤ lpNorm μ p f + lpNorm μ p g := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  unfold lpNorm
  rw [← Lp.norm_toLp (f - g) (hf.sub hg), hf.toLp_sub hg,
    ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact norm_sub_le _ _

theorem lpNorm_congr_ae {f g : α → E} (heq : f =ᵐ[μ] g) :
    lpNorm μ p f = lpNorm μ p g := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae heq]

end

section

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure α} {p : ℝ≥0∞}

theorem lpNorm_le_mul {f : α → E} {g : α → F} {a : ℝ} (ha : 0 ≤ a)
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖g x‖) :
    lpNorm μ p f ≤ a * lpNorm μ p g := by
  have hm : eLpNorm f p μ ≤ eLpNorm (a • g) p μ := by
    refine eLpNorm_mono_ae hf ?_
    filter_upwards [h] with x hx
    simpa [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] using hx
  have hfin : eLpNorm (a • g) p μ ≠ ∞ := (hg.const_smul a).eLpNorm_ne_top
  unfold lpNorm
  calc
    _ ≤ (eLpNorm (a • g) p μ).toReal := ENNReal.toReal_mono hfin hm
    _ = a * (eLpNorm g p μ).toReal := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [Real.norm_eq_abs, abs_of_nonneg ha]

end

section

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α}

theorem integral_inner_memLp {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ⟪f x, g x⟫_ℝ ∂μ) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem integrable_inner_memLp {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  apply (integrable_congr ?_).mp (MeasureTheory.L2.integrable_inner (hf.toLp f) (hg.toLp g))
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Testing a linear weak difference equation with its own solution controls its gradient. -/
theorem lpNorm_le_of_energy_identity {f g : α → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ)
    (heq : (∫ x, ⟪f x, f x⟫_ℝ ∂μ) + (∫ x, ⟪g x, f x⟫_ℝ ∂μ) = 0) :
    lpNorm μ 2 f ≤ lpNorm μ 2 g := by
  unfold lpNorm
  rw [← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  rw [integral_inner_memLp hf hf, integral_inner_memLp hg hf, real_inner_self_eq_norm_sq] at heq
  have h := abs_real_inner_le_norm (hg.toLp g) (hf.toLp f)
  have hn := norm_nonneg (hf.toLp f)
  have hng := norm_nonneg (hg.toLp g)
  rcases eq_or_lt_of_le hn with h0 | hpos
  · linarith
  · have hh := (neg_le_abs _).trans h
    nlinarith

end

end DeGiorgiCartesian
