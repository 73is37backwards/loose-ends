module
public import problems.klee_universal_simplex_sections.lean.Upper
public import problems.klee_universal_simplex_sections.lean.Reindex

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix

/-- Boundedness and strict feasibility rule out a zero matrix in positive
dimension. -/
theorem nonzero_of_bounded_strict {ι κ : Type*} [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ ℝ) (b : ι→ℝ) (hbd : CoordBounded (polytope A b))
    (hst : StrictPoint A b) : A ≠ 0 := by
  intro hA
  obtain ⟨z,hz⟩ := hst
  obtain ⟨R,hR⟩ := hbd
  have hall (x : κ→ℝ) : x ∈ polytope A b := by
    intro i
    rw [hA,Matrix.zero_mulVec]
    have h := hz i
    rw [hA,Matrix.zero_mulVec] at h
    exact h.le
  let j : κ := Classical.choice inferInstance
  have h := hR (fun _=>|R|+1) (hall _) j
  simp only [abs_of_nonneg (by positivity : 0≤|R|+1)] at h
  linarith [le_abs_self R]

/-- Every bounded full-dimensional n-polytope with r+1 facets (or merely
r+1 describing halfspaces with strict feasibility) occurs up to similarity
as a proper section of the fixed (n+r)-cube, n=d+1≥1. -/
theorem cube_general_facet_bound (d r : ℕ)
    (A : Matrix (Fin (r+1)) (Fin (d+1)) ℝ) (b : Fin (r+1)→ℝ)
    (hbd : CoordBounded (polytope A b)) (hst : StrictPoint A b) :
    ∃ (Q : Matrix (Fin (d+1+r)) (Fin (d+1)) ℝ) (δ : ℝ)
      (y : Fin (d+1+r) → ℝ),
      Qᵀ * Q = 1 ∧ 0 < δ ∧
      (∀ x, x ∈ polytope A b ↔ y + δ • (Q *ᵥ x) ∈ cube (Fin (d+1+r))) ∧
      ∃ x ∈ polytope A b, ∀ i,
        0 < (y + δ • (Q *ᵥ x)) i ∧ (y + δ • (Q *ᵥ x)) i < 1 := by
  classical
  obtain ⟨Q,δ,y,hQ,hδ,hS,x,hx,hproper⟩ :=
    cube_universal_facets A b (nonzero_of_bounded_strict A b hbd hst) hbd hst
  let f : Fin (d+1+r) ≃ Fin (r+1) ⊕ Fin d := Fintype.equivOfCardEq (by simp; omega)
  let Q' := Q.submatrix f id
  let y' := y ∘ f
  have hQ' : Q'ᵀ * Q' = 1 := by
    dsimp [Q']
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hQ]
    rfl
  have hmap (z : Fin (d+1)→ℝ) (i : Fin (d+1+r)) :
      (y'+δ • (Q' *ᵥ z)) i = (y+δ • (Q *ᵥ z)) (f i) := by
    simp [Q',y',Matrix.mulVec,dotProduct]
  refine ⟨Q',δ,y',hQ',hδ,?_,x,hx,?_⟩
  · intro z
    rw [hS]
    constructor
    · intro hz i
      rw [hmap]
      exact hz (f i)
    · intro hz i
      have h := hz (f.symm i)
      rw [hmap] at h
      simpa using h
  · intro i
    rw [hmap]
    exact hproper (f i)

end KleeSimilarity
