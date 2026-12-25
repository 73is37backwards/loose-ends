module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Abel

@[expose] public section
namespace SimplexShadow.AffineTransfer

variable {V W P Q : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
variable [AddCommGroup W] [Module ℝ W] [AddTorsor W Q]

/-- There is a single translation for each direction, and a pointwise
containment witness on each original line. This formulation makes sense on affine spaces. -/
def LineHides (K L : Set P) : Prop :=
  ∀ u : V, u ≠ 0 → ∃ d : V, ∀ x ∈ K, ∃ t : ℝ, ((t • u + d) +ᵥ x) ∈ L

theorem lineHides_image {K L : Set P} (e : P ≃ᵃ[ℝ] Q) (h : LineHides K L) :
    LineHides (e '' K) (e '' L) := by
  intro u hu
  have hne : e.linear.symm u ≠ 0 := by
    intro he
    apply hu
    simpa using congrArg e.linear he
  obtain ⟨d,hd⟩ := h (e.linear.symm u) hne
  refine ⟨e.linear d, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht⟩ := hd x hx
  refine ⟨t, ((t • e.linear.symm u + d) +ᵥ x), ht, ?_⟩
  rw [e.map_vadd, map_add, map_smul, e.linear.apply_symm_apply]

/-- Affine invariance holds for every set, with no convexity hypotheses.
The viewing direction transforms by the *linear* part of the equivalence. -/
theorem lineHides_image_iff {K L : Set P} (e : P ≃ᵃ[ℝ] Q) :
    LineHides (e '' K) (e '' L) ↔ LineHides K L := by
  constructor
  · intro h
    have h' := lineHides_image e.symm h
    simpa only [Set.image_image, Function.comp_def, e.symm_apply_apply,
      Set.image_id'] using h'
  · exact lineHides_image e

#print axioms lineHides_image_iff
section Euclidean
open scoped InnerProductSpace
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- The projections here are mathlib's orthogonal projections onto actual
codimension-one subspaces, not projections onto a coordinate quotient. -/
def EuclideanHides (K L : Set E) : Prop :=
  ∀ u : E, u ≠ 0 →
    let S := (Submodule.span ℝ ({u} : Set E))ᗮ
    ∃ d : S, ∀ x ∈ K, ∃ y ∈ L, S.orthogonalProjectionOnto y = d + S.orthogonalProjectionOnto x

theorem euclideanHides_iff {K L : Set E} : EuclideanHides K L ↔ LineHides K L := by
  constructor
  · intro h u hu
    let B := Submodule.span ℝ ({u} : Set E)
    let S := Bᗮ
    obtain ⟨d,hd⟩ := h u hu
    refine ⟨(d : E), ?_⟩
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hd x hx
    have hz : S.orthogonalProjectionOnto (y - (d : E) - x) = 0 := by
      rw [map_sub, map_sub, S.orthogonalProjectionOnto_mem_subspace_eq_self, hy']
      abel
    have hm : y - (d : E) - x ∈ B := by
      have hh := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz
      simpa only [S, Submodule.orthogonal_orthogonal] using hh
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
    refine ⟨t, ?_⟩
    change (t • u + (d : E)) + x ∈ L
    rw [ht]
    convert hy using 1; abel
  · intro h u hu
    let B := Submodule.span ℝ ({u} : Set E)
    let S := Bᗮ
    obtain ⟨d,hd⟩ := h u hu
    refine ⟨S.orthogonalProjectionOnto d, ?_⟩
    intro x hx
    obtain ⟨t,ht⟩ := hd x hx
    refine ⟨(t • u + d) + x, ht, ?_⟩
    have hz : S.orthogonalProjectionOnto u = 0 :=
      B.orthogonalProjectionOnto_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self u)
    change S.orthogonalProjectionOnto _ = _
    rw [map_add, map_add, map_smul, hz, smul_zero, zero_add]

theorem euclideanHides_affine_image_iff {K L : Set E} (e : E ≃ᵃ[ℝ] E') :
    EuclideanHides (e '' K) (e '' L) ↔ EuclideanHides K L := by
  rw [euclideanHides_iff, euclideanHides_iff, lineHides_image_iff]

#print axioms euclideanHides_affine_image_iff
end Euclidean

end SimplexShadow.AffineTransfer
