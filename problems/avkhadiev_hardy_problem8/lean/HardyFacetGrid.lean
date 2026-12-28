module
public import problems.avkhadiev_hardy_problem8.lean.HardyLatticeSampling

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Module
open scoped ENNReal Pointwise
namespace HardyFacetGrid
open HardyLatticeSampling
noncomputable section

abbrev Lattice (a : ℝ) (ha : 0 < a) :=
  (Submodule.span ℤ (Set.range (scaledBasis a ha))).toAddSubgroup

/-- Every coordinate of a scaled-coordinate lattice element is an integer multiple of a. -/
theorem lattice_coord (a : ℝ) (ha : 0 < a)
    (g : Lattice a ha) (i : Fin 2) :
    ∃ k : ℤ, (g : Fin 2 → ℝ) i = a * (k : ℝ) := by
  obtain ⟨k,hk⟩ :=
    ((scaledBasis a ha).mem_span_iff_repr_mem ℤ (g : Fin 2 → ℝ)).mp g.property i
  have heq : (scaledBasis a ha).repr (g : Fin 2 → ℝ) i = a⁻¹ * (g : Fin 2 → ℝ) i := by
    unfold scaledBasis
    rw [Basis.repr_isUnitSMul, Pi.basisFun_repr, Units.smul_def, Units.val_inv_eq_inv_val,
      IsUnit.unit_spec, smul_eq_mul]
  change (k : ℝ) = _ at hk
  rw [heq] at hk
  exact ⟨k, by field_simp [ha.ne'] at hk; linarith⟩

/-- Distinct lattice elements have some coordinate separated by at least the mesh;
the same is true after translation. -/
theorem translated_separation (a : ℝ) (ha : 0 < a)
    (x : Fin 2 → ℝ) (g h : Lattice a ha) (hne : g ≠ h) :
    ∃ i : Fin 2, a ≤ |(g +ᵥ x) i - (h +ᵥ x) i| := by
  have hcoord : ∃ i : Fin 2, (g : Fin 2 → ℝ) i ≠ (h : Fin 2 → ℝ) i := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := hcoord
  obtain ⟨k,hk⟩ := lattice_coord a ha (g-h) i
  change (g : Fin 2 → ℝ) i - (h : Fin 2 → ℝ) i = _ at hk
  have hkne : k ≠ 0 := by
    intro hz
    simp [hz] at hk
    exact hi (sub_eq_zero.mp hk)
  have hkabs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
  refine ⟨i, ?_⟩
  change a ≤ |((g : Fin 2 → ℝ) i + x i) - ((h : Fin 2 → ℝ) i + x i)|
  rw [show (g : Fin 2 → ℝ) i + x i - ((h : Fin 2 → ℝ) i + x i) =
    (g : Fin 2 → ℝ) i - (h : Fin 2 → ℝ) i by ring, hk, abs_mul, abs_of_pos ha]
  simpa using mul_le_mul_of_nonneg_left hkabs ha.le

/-- The actual closed tangent prism in common orthogonal horizontal and vertical
coordinates. The last coordinate is depth from the common facet. -/
def tangentPrism (center : Fin 2 → ℝ) (l ε : ℝ) : Set ((Fin 2 → ℝ) × ℝ) :=
  {z | (∀ i, |z.1 i - center i| ≤ l) ∧ -2*ε*l ≤ z.2 ∧ z.2 ≤ 0}

/-- Every pair of points in two translated grid prisms has a horizontal coordinate
gap at least twice the packing margin. -/
theorem prism_gap (γ l ε : ℝ) (hγ : 0 < γ) (hl : 0 < l)
    (x : Fin 2 → ℝ)
    (g h : Lattice (2*(1+γ)*l) (by positivity)) (hne : g ≠ h)
    (u v : (Fin 2 → ℝ) × ℝ)
    (hu : u ∈ tangentPrism (g +ᵥ x) l ε)
    (hv : v ∈ tangentPrism (h +ᵥ x) l ε) :
    ∃ i : Fin 2, 2*γ*l ≤ |u.1 i - v.1 i| := by
  obtain ⟨i,hi⟩ := translated_separation _ (by positivity) x g h hne
  refine ⟨i, ?_⟩
  have htri : |(g +ᵥ x) i - (h +ᵥ x) i| ≤
      |u.1 i - (g +ᵥ x) i| + |u.1 i - v.1 i| + |v.1 i - (h +ᵥ x) i| := by
    calc
      _ = |((g +ᵥ x) i - u.1 i) + (u.1 i - v.1 i) + (v.1 i - (h +ᵥ x) i)| := by congr 1; ring
      _ ≤ |((g +ᵥ x) i - u.1 i) + (u.1 i - v.1 i)| + |v.1 i - (h +ᵥ x) i| := abs_add_le _ _
      _ ≤ _ := by
        gcongr
        rw [abs_sub_comm (u.1 i) ((g +ᵥ x) i)]
        exact abs_add_le _ _
  have hu' := hu.1 i
  have hv' := hv.1 i
  nlinarith

theorem tangentPrisms_disjoint (γ l ε : ℝ) (hγ : 0 < γ) (hl : 0 < l)
    (x : Fin 2 → ℝ)
    (g h : Lattice (2*(1+γ)*l) (by positivity)) (hne : g ≠ h) :
    Disjoint (tangentPrism (g +ᵥ x) l ε) (tangentPrism (h +ᵥ x) l ε) := by
  rw [Set.disjoint_left]
  intro z hz h'z
  obtain ⟨i,hi⟩ := prism_gap γ l ε hγ hl x g h hne z z hz h'z
  simp at hi
  have hp : 0 < 2*γ*l := by positivity
  linarith

/-- Exact shifted-grid sampling with nonzero sample weights only, and pairwise
disjoint closed tangent prisms. The sites therefore lie in any prescribed set
outside which the weight vanishes. -/
theorem finite_facet_grid (γ l ε : ℝ) (hγ : 0 < γ) (hl : 0 < l)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (K : Set (Fin 2 → ℝ)) (hK : ∀ y ∉ K, f y = 0)
    (C : ℝ≥0∞)
    (hstrict : C * ENNReal.ofReal ((2*(1+γ)*l)^2) < ∫⁻ y, f y) :
    ∃ x ∈ ZSpan.fundamentalDomain (scaledBasis (2*(1+γ)*l) (by positivity)),
      ∃ s : Finset (Lattice (2*(1+γ)*l) (by positivity)),
      (C < ∑ g ∈ s, f (g +ᵥ x)) ∧
      (∀ g ∈ s, f (g +ᵥ x) ≠ 0 ∧ g +ᵥ x ∈ K) ∧
      (∀ g ∈ s, ∀ h ∈ s, g ≠ h →
        Disjoint (tangentPrism (g +ᵥ x) l ε) (tangentPrism (h +ᵥ x) l ε)) := by
  classical
  obtain ⟨x,hx,s,hs⟩ := scaled_lattice_finite_sample _ (by positivity) f hf C hstrict
  let t := s.filter (fun g => f (g +ᵥ x) ≠ 0)
  have ht : ∑ g ∈ t, f (g +ᵥ x) = ∑ g ∈ s, f (g +ᵥ x) := by
    dsimp [t]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g hg
    by_cases h : f (g +ᵥ x) = 0 <;> simp [h]
  refine ⟨x,hx,t,by rwa [ht],?_,?_⟩
  · intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    exact ⟨hg', by by_contra h; exact hg' (hK _ h)⟩
  · intro g _ h _ hne
    exact tangentPrisms_disjoint γ l ε hγ hl x g h hne

#print axioms lattice_coord
#print axioms translated_separation
#print axioms prism_gap
#print axioms tangentPrisms_disjoint
#print axioms finite_facet_grid
end
end HardyFacetGrid

end AvkhadievHardyProblem8
