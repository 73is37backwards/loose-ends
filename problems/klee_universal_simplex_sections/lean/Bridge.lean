module
public import problems.klee_universal_simplex_sections.lean.Upper
public import problems.klee_universal_simplex_sections.lean.Reindex

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix

/-- The upper theorem in arbitrary finite coordinate/facet labels and with
ambient dimension exactly `2(d+1)`. It preserves the proper-section witness. -/
theorem cube_universal_indexed {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hi : Fintype.card ι = d+2) (hk : Fintype.card κ = d+1)
    (A : Matrix ι κ ℝ) (b : ι→ℝ) (hne : A ≠ 0)
    (hbd : CoordBounded (polytope A b)) (hstrict : StrictPoint A b) :
    ∃ (Q : Matrix (Fin (2*(d+1))) κ ℝ) (δ : ℝ)
      (y : Fin (2*(d+1)) → ℝ),
      Qᵀ * Q = 1 ∧ 0 < δ ∧
      (∀ x, x ∈ polytope A b ↔ y + δ • (Q *ᵥ x) ∈ cube (Fin (2*(d+1)))) ∧
      ∃ x ∈ polytope A b, ∀ i,
        0 < (y + δ • (Q *ᵥ x)) i ∧ (y + δ • (Q *ᵥ x)) i < 1 := by
  classical
  let e : Fin (d+1) ≃ κ := Fintype.equivOfCardEq (by simpa using hk.symm)
  let g : Fin (d+2) ≃ ι := Fintype.equivOfCardEq (by simpa using hi.symm)
  let f : Fin (2*(d+1)) ≃ (Fin (d+2)) ⊕ Fin d :=
    Fintype.equivOfCardEq (by simp; omega)
  let A' := A.submatrix g e
  let b' := b ∘ g
  have hne' : A' ≠ 0 := by
    intro H
    apply hne
    ext i j
    have H' := congrFun (congrFun H (g.symm i)) (e.symm j)
    simpa [A', Matrix.submatrix_apply] using H'
  obtain ⟨Q,δ,y,hQ,hδ,hsec,x₀,hx₀,hproper⟩ := cube_universal A' b' hne'
    (polytope_reindex_bounded A b g e hbd) (polytope_reindex_strict A b g e hstrict)
  let Q' := Q.submatrix f e.symm
  let y' := y ∘ f
  have hQ' : Q'ᵀ * Q' = 1 := by
    dsimp [Q']
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hQ,Matrix.submatrix_one_equiv]
  have htarget (x : κ→ℝ) : x ∘ e ∈ polytope A' b' ↔ x ∈ polytope A b := by
    dsimp [A',b']
    rw [polytope_reindex]
    change ((x ∘ e) ∘ e.symm) ∈ polytope A b ↔ _
    have he : (x ∘ e) ∘ e.symm = x := by funext j; simp [Function.comp_apply]
    rw [he]
  have hmap (x : κ→ℝ) (i : Fin (2*(d+1))) :
      (y'+δ • (Q' *ᵥ x)) i = (y+δ • (Q *ᵥ (x ∘ e))) (f i) := by
    dsimp [Q',y']
    rw [Matrix.submatrix_mulVec_equiv]
    rfl
  refine ⟨Q',δ,y',hQ',hδ,?_,?_⟩
  · intro x
    rw [← htarget x,hsec]
    constructor
    · intro hx i
      rw [hmap]
      exact hx (f i)
    · intro hx i
      have H := hx (f.symm i)
      rw [hmap] at H
      simpa using H
  · let x := x₀ ∘ e.symm
    have he : x ∘ e = x₀ := by funext j; simp [x,Function.comp_apply]
    refine ⟨x,(htarget x).mp (he ▸ hx₀),?_⟩
    intro i
    rw [hmap,he]
    exact hproper (f i)

/-- The cube as a finite halfspace intersection. -/
def cubeA (D : ℕ) : Matrix (Fin D ⊕ Fin D) (Fin D) ℝ :=
  stack (-1) 1

def cubeB (D : ℕ) : Fin D ⊕ Fin D → ℝ := Sum.elim (fun _=>0) (fun _=>1)

theorem cube_polytope (D : ℕ) : polytope (cubeA D) (cubeB D) = cube (Fin D) := by
  ext x
  constructor
  · intro h i
    have hl := h (Sum.inl i)
    have hr := h (Sum.inr i)
    change ((-1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ x) i ≤ 0 at hl
    change ((1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ x) i ≤ 1 at hr
    rw [Matrix.neg_mulVec,Matrix.one_mulVec] at hl
    rw [Matrix.one_mulVec] at hr
    exact ⟨by simpa using hl,hr⟩
  · intro h i
    rcases i with i|i
    · change ((-1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ x) i ≤ 0
      rw [Matrix.neg_mulVec,Matrix.one_mulVec]
      simpa using (h i).1
    · change ((1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ x) i ≤ 1
      rw [Matrix.one_mulVec]
      exact (h i).2

theorem cube_bounded (D : ℕ) : CoordBounded (cube (Fin D)) :=
  ⟨1,fun x hx i => by rw [abs_of_nonneg (hx i).1]; exact (hx i).2⟩

theorem cube_strict (D : ℕ) : StrictPoint (cubeA D) (cubeB D) := by
  refine ⟨fun _ => 1/2,?_⟩
  intro i
  rcases i with i|i
  · change ((-1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ (fun _=>1/2)) i < 0
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    norm_num
  · change ((1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ (fun _=>1/2)) i < 1
    rw [Matrix.one_mulVec]
    norm_num

end KleeSimilarity
