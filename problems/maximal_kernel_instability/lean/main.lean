module

public import problems.maximal_kernel_instability.lean.OpenDense
public import problems.maximal_kernel_instability.lean.SignedBridge

@[expose] public section

open Set MeasureTheory
namespace KernelInstability

theorem l1Distance_symm (K H : ℝ → ℝ) : L1Distance K H = L1Distance H K := by
  unfold L1Distance
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]

/-- Carneiro–Weigt Conjecture 1.1 is false for a normalized radial kernel,
even with a nonnegative compactly supported step input. -/
theorem carneiro_weigt_refutation :
    ∃ K : ℝ → ℝ, RadialKernel K ∧
      ∃ f : ℝ → ℝ, BoundedVariationOn f univ ∧
      eVariationOn f univ < eVariationOn (SignedMaximal K f) univ := by
  refine ⟨TwoWall.K, TwoWall.K_radial, TwoWall.input, ?_, ?_⟩
  · exact ne_top_of_lt (by
      exact TwoWall.convolution_counterexample)
  · exact TwoWall.convolution_counterexample

/-- Relative L1 openness and density of failure of variation contraction
for general real BV inputs. -/
theorem generic_noncontraction :
    (∀ K : ℝ → ℝ, RadialKernel K →
      (∃ f : ℝ → ℝ, BoundedVariationOn f univ ∧
        eVariationOn f univ < eVariationOn (SignedMaximal K f) univ) →
      ∃ δ > 0, ∀ H : ℝ → ℝ, RadialKernel H → L1Distance K H < δ →
        ∃ f : ℝ → ℝ, BoundedVariationOn f univ ∧
          eVariationOn f univ < eVariationOn (SignedMaximal H f) univ) ∧
    (∀ K : ℝ → ℝ, RadialKernel K → ∀ ρ > 0,
      ∃ G : ℝ → ℝ, RadialKernel G ∧ L1Distance K G < ρ ∧
        ∃ f : ℝ → ℝ, BoundedVariationOn f univ ∧
          eVariationOn f univ < eVariationOn (SignedMaximal G f) univ) := by
  constructor
  · intro K hK hbad
    obtain ⟨δ,hδ,hh⟩ := bad_kernel_open K hK ((bad_iff_signed_failure K).mpr hbad)
    exact ⟨δ,hδ,fun H hH hd => (bad_iff_signed_failure H).mp (hh H hH hd)⟩
  · intro K hK ρ hρ
    obtain ⟨G,hG,hd,hbad⟩ := TwoWall.bad_kernel_dense K hK hρ
    exact ⟨G,hG,by rwa [l1Distance_symm],(bad_iff_signed_failure G).mp hbad⟩

end KernelInstability
