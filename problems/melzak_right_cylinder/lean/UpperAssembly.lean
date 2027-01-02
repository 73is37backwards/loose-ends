module
public import problems.melzak_right_cylinder.lean.Upper
public import problems.melzak_right_cylinder.lean.Stretch
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

noncomputable section

/-- The upper example is an actual anisotropic simplex in Euclidean space.
All frame and stretch properties are constructed and checked internally. -/
theorem melzak_upper_from_sections {n : ℕ} (hn : 2≤n)
    (facts : UpperMeasureFacts n)
    (hsections : ∀ f : FlatFrame n, ∀ u s, ‖u‖=1 →
      area (simplex f.ν) u s ≤ 32*vol (simplex f.ν)) :
    ∃ K : Set (E n), Body K ∧
      ∀ C : Set (E n), RightCylinder C → C⊆K →
        vol C ≤ (384*Real.sqrt 2/Real.sqrt (n:ℝ))*vol K := by
  obtain ⟨f⟩ := flatFrame_exists hn
  have hn' : 0<n := by omega
  refine ⟨affineImage (simplex f.ν) (stretch n) 0, ?_⟩
  apply stretched_simplex_upper hn facts f.ν f.norm_one f.sum_zero
    _ f.reconstruct (f.abs_inner_sum_ge hn') (hsections f) (stretch n)
      (stretch_selfAdjoint n) (stretch_unit_max hn')
  intro i j
  simpa only [neg_div] using f.inner_eq i j

end
end MelzakCylinder
