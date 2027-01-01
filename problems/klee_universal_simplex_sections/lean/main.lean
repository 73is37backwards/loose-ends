module
public import problems.klee_universal_simplex_sections.lean.Vertices
public import problems.klee_universal_simplex_sections.lean.Lower
public import problems.klee_universal_simplex_sections.lean.GeneralFacets

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix BigOperators
noncomputable section

/-- All the barycentric slacks determine a point uniquely. -/
theorem flat_slack_inj (d : ℕ) (e : ℝ) (he : e > 0) :
    Function.Injective (slack (flatA d e) (flatB d)) := by
  intro x y h
  have hh (i : Vertex d) := congrFun h i
  have h0 := hh none
  rw [slack_flat_apex,slack_flat_apex] at h0
  have hne : e⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt he)
  have heq : x none = y none := mul_left_cancel₀ hne h0
  funext j
  cases j with
  | none => exact heq
  | some i =>
    have H := hh (some (some i))
    rw [slack_flat_some,slack_flat_some,heq] at H
    linarith

/-- The diagonal barycentric-slack matrix proves affine independence of the
explicit flattened simplex vertices. -/
theorem flat_vertices_affineIndependent (d : ℕ) (e : ℝ) (he : e > 0) :
    AffineIndependent ℝ (vertex d e) := by
  apply (affineIndependent_iff_of_fintype ℝ (vertex d e)).mpr
  intro w hs hw i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs 0,
    Finset.weightedVSubOfPoint_apply] at hw
  simp only [vsub_eq_sub,sub_zero] at hw
  have hx : ∑ j : Vertex d,w j * ((flatA d e) *ᵥ vertex d e j) i = 0 := by
    have H := congrFun (congrArg (fun x => flatA d e *ᵥ x) hw) i
    change (flatA d e *ᵥ (∑ j : Vertex d,w j • vertex d e j)) i = (flatA d e *ᵥ 0) i at H
    simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_zero, Pi.zero_apply] using H
  have hvan : ∑ j : Vertex d,w j * slack (flatA d e) (flatB d) (vertex d e j) i = 0 := by
    simp only [slack,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,zero_mul,hx,sub_zero]
  simpa [flat_vertex_slack d e he,mul_ite] using hvan

/-- The flattened halfspace intersection is the convex hull of its explicit
affinely independent vertices, with no external geometric premise. -/
theorem flat_vertices_hull (d : ℕ) (e : ℝ) (he : e > 0) :
    polytope (flatA d e) (flatB d) = convexHull ℝ (Set.range (vertex d e)) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    let w := slack (flatA d e) (flatB d) x
    have hs : ∑ i,w i = 1 := flat_sum_slack d e he x
    have hw (i : Vertex d) : 0 ≤ w i := sub_nonneg.mpr (hx i)
    have hrepr : ∑ i,w i • vertex d e i = x := by
      apply flat_slack_inj d e he
      funext i
      rw [slack_comb _ _ Finset.univ _ _ hs]
      simp [flat_vertex_slack d e he,mul_ite,w]
    rw [← hrepr]
    exact (convex_convexHull ℝ _).sum_mem (fun i _=>hw i) hs
      (fun i _=>subset_convexHull ℝ _ ⟨i,rfl⟩)
  · apply convexHull_min
    · rintro x ⟨i,rfl⟩
      exact vertex_mem d e he i
    · intro x hx y hy a b ha hb hab i
      have h := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [← add_mul,hab,one_mul] at h
      exact h

/-- Universal sections in a fixed n-dimensional coordinate space, ranging
over the convex hulls of every family of n+1 affinely independent vertices. -/
def VertexSimplexUniversal (d D : ℕ) (P : Set (Fin D → ℝ)) : Prop :=
  ∀ v : Vertex d → Coord d → ℝ, AffineIndependent ℝ v →
    SimilarSection (convexHull ℝ (Set.range v)) P

/-- An arbitrary bounded finite intersection of halfspaces universal for all
nondegenerate (d+1)-simplices needs dimension at least 2(d+1), for d ≥ 1. -/
theorem vertex_simplex_universal_lower {ι : Type*} [Fintype ι] (d D : ℕ)
    (hd : 0 < d) (A : Matrix ι (Fin D) ℝ) (b : ι→ℝ)
    (hbounded : CoordBounded (polytope A b))
    (hall : VertexSimplexUniversal d D (polytope A b)) :
    2*(d+1) ≤ D := by
  apply flat_simplex_lower d D hd A b hbounded
  intro e he
  rw [flat_vertices_hull d e he]
  exact hall (vertex d e) (flat_vertices_affineIndependent d e he)

/-- The matching upper for every actual simplex; the stronger proper-section
witness is also available in every_vertex_simplex_cube. -/
theorem cube_vertex_simplex_universal (d : ℕ) :
    VertexSimplexUniversal d (2*(d+1)) (cube (Fin (2*(d+1)))) := by
  intro v hv
  obtain ⟨Q,δ,y,hQ,hδ,hS,_⟩ :=
    every_vertex_simplex_cube (d:=d) (ι:=Vertex d) (κ:=Coord d)
      (by simp [Vertex,Coord]) (by simp [Coord]) v hv
  exact ⟨Q,δ,y,hQ,hδ,hS⟩

/-- Exact minimum ambient dimension of a bounded polytope simultaneously
universal for every nondegenerate n-simplex (n=d+1≥2). The minimizing
polytope is a cube, and all sections of that cube may be chosen proper. -/
theorem exact_simplex_similarity_dimension (d : ℕ) (hd : 0 < d) :
    IsLeast { D : ℕ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin D) ℝ) (b : Fin m→ℝ),
      CoordBounded (polytope A b) ∧ StrictPoint A b ∧
      VertexSimplexUniversal d D (polytope A b) } (2*(d+1)) := by
  constructor
  · let D := 2*(d+1)
    let e : Fin (D+D) ≃ Fin D ⊕ Fin D := Fintype.equivOfCardEq (by simp)
    let A := (cubeA D).submatrix e id
    let b := cubeB D ∘ e
    have hP : polytope A b = cube (Fin D) := by
      ext x
      rw [← cube_polytope D]
      constructor
      · intro hx i
        have h := hx (e.symm i)
        simpa [A,b,Matrix.mulVec,dotProduct] using h
      · intro hx i
        have h := hx (e i)
        simpa [A,b,Matrix.mulVec,dotProduct] using h
    refine ⟨D+D,A,b,?_,?_,?_⟩
    · rw [hP]
      exact cube_bounded D
    · obtain ⟨x,hx⟩ := cube_strict D
      refine ⟨x,fun i=>?_⟩
      have h := hx (e i)
      simpa [A,b,Matrix.mulVec,dotProduct] using h
    · rw [hP]
      exact cube_vertex_simplex_universal d
  · rintro D ⟨m,A,b,hbd,_,hU⟩
    exact vertex_simplex_universal_lower d D hd A b hbd hU

/-- Same universal property with a point of the section in the strict
interior of the ambient polytope. -/
def ProperVertexSimplexUniversal {ι : Type*} [Fintype ι] (d D : ℕ)
    (A : Matrix ι (Fin D) ℝ) (b : ι→ℝ) : Prop :=
  ∀ v : Vertex d → Coord d → ℝ, AffineIndependent ℝ v →
    ∃ (Q : Matrix (Fin D) (Coord d) ℝ) (δ : ℝ) (y : Fin D → ℝ),
      Qᵀ * Q = 1 ∧ 0 < δ ∧
      (∀ x, x ∈ convexHull ℝ (Set.range v) ↔ y + δ • (Q *ᵥ x) ∈ polytope A b) ∧
      ∃ x ∈ convexHull ℝ (Set.range v), ∀ i,
        (A *ᵥ (y + δ • (Q *ᵥ x))) i < b i

theorem proper_vertex_universal_forget {ι : Type*} [Fintype ι] {d D : ℕ}
    {A : Matrix ι (Fin D) ℝ} {b : ι→ℝ}
    (h : ProperVertexSimplexUniversal d D A b) :
    VertexSimplexUniversal d D (polytope A b) := by
  intro v hv
  obtain ⟨Q,δ,y,hQ,hδ,hS,_⟩ := h v hv
  exact ⟨Q,δ,y,hQ,hδ,hS⟩

/-- Literal exact proper-section dimension, i.e. Klee's finite-polytope
similarity universality for nondegenerate n-simplices. -/
theorem exact_proper_simplex_similarity_dimension (d : ℕ) (hd : 0 < d) :
    IsLeast { D : ℕ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin D) ℝ) (b : Fin m→ℝ),
      CoordBounded (polytope A b) ∧ StrictPoint A b ∧
      ProperVertexSimplexUniversal d D A b } (2*(d+1)) := by
  constructor
  · let D := 2*(d+1)
    let e : Fin (D+D) ≃ Fin D ⊕ Fin D := Fintype.equivOfCardEq (by simp)
    let A := (cubeA D).submatrix e id
    let b := cubeB D ∘ e
    have hP : polytope A b = cube (Fin D) := by
      ext x
      rw [← cube_polytope D]
      constructor
      · intro hx i
        have h := hx (e.symm i)
        simpa [A,b,Matrix.mulVec,dotProduct] using h
      · intro hx i
        have h := hx (e i)
        simpa [A,b,Matrix.mulVec,dotProduct] using h
    refine ⟨D+D,A,b,?_,?_,?_⟩
    · rw [hP]
      exact cube_bounded D
    · obtain ⟨x,hx⟩ := cube_strict D
      refine ⟨x,fun i=>?_⟩
      have h := hx (e i)
      simpa [A,b,Matrix.mulVec,dotProduct] using h
    · intro v hv
      obtain ⟨Q,δ,y,hQ,hδ,hS,x,hx,hint⟩ :=
        every_vertex_simplex_cube (d:=d) (ι:=Vertex d) (κ:=Coord d)
          (by simp [Vertex,Coord]) (by simp [Coord]) v hv
      refine ⟨Q,δ,y,hQ,hδ,fun z=>by rw [hP]; exact hS z,x,hx,fun i=>?_⟩
      let z := y + δ • (Q *ᵥ x)
      have hrow (j : Fin D ⊕ Fin D) : (cubeA D *ᵥ z) j < cubeB D j := by
        cases j with
        | inl j =>
          change ((-1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ z) j < 0
          rw [Matrix.neg_mulVec,Matrix.one_mulVec,Pi.neg_apply]
          exact neg_neg_of_pos (hint j).1
        | inr j =>
          change ((1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ z) j < 1
          rw [Matrix.one_mulVec]
          exact (hint j).2
      have h := hrow (e i)
      simpa [A,b,z,Matrix.mulVec,dotProduct] using h
  · rintro D ⟨m,A,b,hbd,_,hU⟩
    exact vertex_simplex_universal_lower d D hd A b hbd (proper_vertex_universal_forget hU)

end
end KleeSimilarity
