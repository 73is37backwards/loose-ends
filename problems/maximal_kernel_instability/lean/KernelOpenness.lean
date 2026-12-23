module

public import problems.maximal_kernel_instability.lean.KernelNorm
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

set_option warningAsError true

open Filter MeasureTheory Topology Set
namespace KernelInstability

def BadKernel (K : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧ (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) ∧
    eVariationOn F univ < eVariationOn (Maximal K F) univ

/-- Strict expansion is relatively open for normalized radial kernels under
the L¹ distance. The same bounded nonnegative input can witness expansion
for all sufficiently nearby kernels. -/
theorem bad_kernel_neighborhood (K : ℝ → ℝ) (hK : RadialKernel K)
    (F : ℝ → ℝ) (hf : Measurable F) (hf0 : ∀ x, 0 ≤ F x)
    (M : ℝ) (hbound : ∀ x, ‖F x‖ ≤ M)
    (hbad : eVariationOn F univ < eVariationOn (Maximal K F) univ) :
    ∃ δ > 0, ∀ H, RadialKernel H → L1Distance K H < δ →
       eVariationOn F univ < eVariationOn (Maximal H F) univ := by
  by_contra! h
  have hex (n : ℕ) : ∃ H : ℝ → ℝ, RadialKernel H ∧
      L1Distance K H < 1/((n:ℝ)+1) ∧
      eVariationOn (Maximal H F) univ ≤ eVariationOn F univ :=
    h _ (by positivity)
  choose H hH hclose hnexp using hex
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hbound 0)
  have hc : Tendsto (fun n : ℕ => M*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have ha : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    have hb : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero] using ha.mul hb
  have hpoint : ∀ x ∈ (univ : Set ℝ),
      Tendsto (fun n : ℕ => Maximal (H n) F x) atTop (𝓝 (Maximal K F x)) := by
    intro x _
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with n hn
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := maximal_lipschitz hK (hH n) F x M hf hbound hf0
    have h2 := mul_le_mul_of_nonneg_left (hclose n).le hM
    rw [Real.dist_eq, sub_zero] at hn
    exact h1.trans_lt (h2.trans_lt ((le_abs_self _).trans_lt hn))
  have hevent := eVariationOn.lowerSemicontinuous_aux hpoint hbad
  obtain ⟨n, hn⟩ := hevent.exists
  exact (not_lt_of_ge (hnexp n)) hn

theorem bad_kernel_open (K : ℝ → ℝ) (hK : RadialKernel K) (hbad : BadKernel K) :
    ∃ δ > 0, ∀ H, RadialKernel H → L1Distance K H < δ → BadKernel H := by
  obtain ⟨F,hf,hf0,⟨M,hbound⟩,hstrict⟩ := hbad
  obtain ⟨δ,hδ,h⟩ := bad_kernel_neighborhood K hK F hf hf0 M hbound hstrict
  exact ⟨δ,hδ,fun H hH hd => ⟨F,hf,hf0,⟨M,hbound⟩,h H hH hd⟩⟩


end KernelInstability
