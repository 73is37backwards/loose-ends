module
public import problems.klee_universal_simplex_sections.lean.Model

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix

/-- Exact coordinate relabellings do not change the similarity-section
relation. -/
theorem similarSection_reindex {κ κ' τ τ' : Type*}
    [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    [Fintype τ] [Fintype τ']
    (S : Set (κ→ℝ)) (P : Set (τ→ℝ)) (e : κ' ≃ κ) (f : τ' ≃ τ)
    (h : SimilarSection S P) : SimilarSection
      {x : κ'→ℝ | x ∘ e.symm ∈ S} {z : τ'→ℝ | z ∘ f.symm ∈ P} := by
  obtain ⟨Q,δ,y,hQ,hδ,h⟩ := h
  refine ⟨Q.submatrix f e,δ,y ∘ f,?_,hδ,?_⟩
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hQ,Matrix.submatrix_one_equiv]
  · intro x
    change x ∘ e.symm ∈ S ↔ ((y ∘ f)+δ • (Q.submatrix f e *ᵥ x)) ∘ f.symm ∈ P
    have H : ((y ∘ f)+δ • (Q.submatrix f e *ᵥ x)) ∘ f.symm =
        y+δ • (Q *ᵥ (x ∘ e.symm)) := by
      rw [Matrix.submatrix_mulVec_equiv]
      funext i
      simp [Function.comp_apply]
    rw [H]
    exact h _

/-- Relabelling the coordinates and the facet labels of a halfspace
intersection. -/
theorem polytope_reindex {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix ι κ ℝ) (b : ι→ℝ) (g : ι' ≃ ι) (e : κ' ≃ κ) :
    polytope (A.submatrix g e) (b ∘ g) =
      {x : κ'→ℝ | x ∘ e.symm ∈ polytope A b} := by
  ext x
  change (∀ i', (A.submatrix g e *ᵥ x) i' ≤ b (g i')) ↔ ∀ i, (A *ᵥ (x∘e.symm)) i ≤ b i
  rw [Matrix.submatrix_mulVec_equiv]
  constructor
  · intro h i
    simpa [Function.comp_apply] using h (g.symm i)
  · intro h i
    exact h (g i)

/-- The diagonal of the inverse relabelling cancels in the halfspace model. -/
theorem polytope_reindex_bounded {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix ι κ ℝ) (b : ι→ℝ) (g : ι' ≃ ι) (e : κ' ≃ κ)
    (h : CoordBounded (polytope A b)) :
    CoordBounded (polytope (A.submatrix g e) (b ∘ g)) := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,?_⟩
  intro x hx j
  rw [polytope_reindex] at hx
  simpa [Function.comp_apply] using hR (x ∘ e.symm) hx (e j)

theorem polytope_reindex_strict {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix ι κ ℝ) (b : ι→ℝ) (g : ι' ≃ ι) (e : κ' ≃ κ)
    (h : StrictPoint A b) : StrictPoint (A.submatrix g e) (b ∘ g) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x ∘ e, ?_⟩
  intro i
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (x ∘ e) ∘ e.symm = x := by funext j; simp [Function.comp_apply]
  rw [he]
  exact hx (g i)

end KleeSimilarity
