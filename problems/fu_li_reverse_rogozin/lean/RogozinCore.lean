module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic

@[expose] public section


noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ReverseRogozin

def UnimodalAt (h : ℝ → ℝ) (m : ℝ) : Prop :=
  MonotoneOn h (Iic m) ∧ AntitoneOn h (Ici m)

def OrderedContraction (T : ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → 0 ≤ T y - T x ∧ T y - T x ≤ y - x

def kernel (h : ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) :=
  ∫ y, h (x - y) ∂μ

theorem ordered_contraction_measurable {T : ℝ → ℝ} (hT : OrderedContraction T) : Measurable T := by
  have hm : Monotone T := by
    intro x y hxy
    exact sub_nonneg.mp (hT x y hxy).1
  exact hm.measurable

theorem mode_align {h T : ℝ → ℝ} {m : ℝ} (hh : UnimodalAt h m)
    (hT : OrderedContraction T) (x y : ℝ) :
    h (x - y) ≤ h (m + T (x - m) - T y) := by
  by_cases hy : y ≤ x - m
  · have H := hT y (x - m) hy
    apply hh.2 <;> (try simp only [mem_Ici]) <;> linarith
  · have H := hT (x - m) y (le_of_not_ge hy)
    apply hh.1 <;> (try simp only [mem_Iic]) <;> linarith

theorem kernel_measurable {h : ℝ → ℝ} (hh : Measurable h) (_μ : Measure ℝ) (x : ℝ) :
    Measurable (fun y => h (x-y)) := hh.comp (measurable_const.sub measurable_id)

theorem kernel_integrable {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun y => h (x-y)) μ := by
  exact Integrable.of_bound (kernel_measurable hh μ x).aestronglyMeasurable B
    (ae_of_all _ (fun y => hB (x-y)))

theorem convolution_transport_pointwise {h T : ℝ → ℝ} (hh : Measurable h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) {m : ℝ} (hm : UnimodalAt h m)
    (hT : OrderedContraction T) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    kernel h μ x ≤ kernel h (μ.map T) (m + T (x-m)) := by
  unfold kernel
  rw [integral_map (ordered_contraction_measurable hT).aemeasurable
    ((kernel_measurable hh (μ.map T) (m + T (x-m))).aestronglyMeasurable)]
  apply integral_mono_ae (kernel_integrable hh hB μ x)
    (Integrable.of_bound ((kernel_measurable hh (μ.map T) (m + T (x-m))).comp
      (ordered_contraction_measurable hT)).aestronglyMeasurable B
      (ae_of_all _ (fun y => hB _)))
  exact ae_of_all _ (mode_align hm hT x)

/-- The nonnegative density form of log-concavity; only strictly positive mixing
    weights are needed, so zero-outside-support values are unambiguous. -/
def LogConcave (g : ℝ → ℝ) : Prop :=
  ∀ x y r, 0 < r → r < 1 →
    g x ^ (1-r) * g y ^ r ≤ g ((1-r)*x + r*y)

end ReverseRogozin

#print axioms ReverseRogozin.convolution_transport_pointwise
