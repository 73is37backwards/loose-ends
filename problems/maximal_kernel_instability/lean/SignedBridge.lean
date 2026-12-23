module

public import problems.maximal_kernel_instability.lean.KernelOpenness
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

set_option warningAsError true

open Filter MeasureTheory Topology Set
namespace KernelInstability

theorem bv_measurable (f : ℝ → ℝ) (hf : BoundedVariationOn f univ) : Measurable f := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hp' : Monotone p := fun a b hab => hp (mem_univ _) (mem_univ _) hab
  have hq' : Monotone q := fun a b hab => hq (mem_univ _) (mem_univ _) hab
  exact hp'.measurable.sub hq'.measurable

theorem bv_bounded (f : ℝ → ℝ) (hf : BoundedVariationOn f univ) :
    ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
  refine ⟨|f 0|+(eVariationOn f univ).toReal,?_⟩
  intro x
  have hd := hf.dist_le (mem_univ x) (mem_univ (0 : ℝ))
  rw [Real.dist_eq] at hd
  rw [Real.norm_eq_abs]
  have h := abs_add_le (f x-f 0) (f 0)
  rw [sub_add_cancel] at h
  linarith

theorem abs_variation_le (f : ℝ → ℝ) :
    eVariationOn (fun x => |f x|) univ ≤ eVariationOn f univ := by
  have h := (lipschitzWith_one_norm (E := ℝ)).lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ f (univ : Set ℝ))
  simpa [Function.comp_def, Real.norm_eq_abs] using h

/-- This is the operator in the source conjecture, with absolute value
inside the dilation average. -/
noncomputable def SignedMaximal (K f : ℝ → ℝ) := Maximal K (fun x => |f x|)

/-- The bad-kernel definition using bounded nonnegative measurable data is
equivalent to failing contraction for some real function of bounded variation. -/
theorem bad_iff_signed_failure (K : ℝ → ℝ) :
    BadKernel K ↔ ∃ f : ℝ → ℝ, BoundedVariationOn f univ ∧
      eVariationOn f univ < eVariationOn (SignedMaximal K f) univ := by
  constructor
  · intro h
    obtain ⟨f,_,hf0,_,hstrict⟩ := h
    have habs : (fun x => |f x|) = f := by
      funext x
      exact abs_of_nonneg (hf0 x)
    refine ⟨f, ne_top_of_lt hstrict, ?_⟩
    simpa [SignedMaximal,habs] using hstrict
  · rintro ⟨f,hBV,hbad⟩
    obtain ⟨M,hM⟩ := bv_bounded f hBV
    refine ⟨(fun x => |f x|),(continuous_abs.measurable.comp (bv_measurable f hBV)),(fun x => abs_nonneg _),⟨M,?_⟩,?_⟩
    · intro x
      simpa only [Real.norm_eq_abs, abs_abs] using hM x
    · exact (abs_variation_le f).trans_lt hbad

end KernelInstability
