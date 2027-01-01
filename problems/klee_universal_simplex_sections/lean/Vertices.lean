module
public import problems.klee_universal_simplex_sections.lean.Bridge
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix BigOperators
noncomputable section

def augMatrix {ι κ : Type*} (v : ι → κ → ℝ) : Matrix (Option κ) ι ℝ :=
  fun i j => match i with | none => 1 | some k => v j k

def augPoint {κ : Type*} (x : κ → ℝ) : Option κ → ℝ :=
  fun | none => 1 | some k => x k

theorem augMatrix_none {ι κ : Type*} [Fintype ι] (v : ι→κ→ℝ) (w : ι→ℝ) :
    (augMatrix v *ᵥ w) none = ∑ i,w i := by
  simp [augMatrix,Matrix.mulVec,dotProduct]

theorem augMatrix_some {ι κ : Type*} [Fintype ι] (v : ι→κ→ℝ) (w : ι→ℝ) (k : κ) :
    (augMatrix v *ᵥ w) (some k) = (∑ i, w i • v i) k := by
  simp [augMatrix,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Affine independence gives injectivity of the linear system of augmented
vertex coordinates. Equal dimensions turn this into a bijection. -/
theorem augLinearEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ + 1)
    (v : ι→κ→ℝ) (hv : AffineIndependent ℝ v) :
    ∃ E : (ι→ℝ) ≃ₗ[ℝ] (Option κ→ℝ), ∀ w, E w = augMatrix v *ᵥ w := by
  classical
  let L := (augMatrix v).mulVecLin
  have hker : ∀ w, L w = 0 → w = 0 := by
    intro w hw
    have hw' : augMatrix v *ᵥ w = 0 := hw
    have hs : ∑ i,w i = 0 := by
      rw [← augMatrix_none v w, hw']
      rfl
    have hvsum : ∑ i,w i • v i = 0 := by
      funext k
      rw [← augMatrix_some v w k,hw']
      rfl
    funext i
    apply (affineIndependent_iff_of_fintype ℝ v).mp hv w hs _ i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs 0,
        Finset.weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub,sub_zero] using hvsum
  have hinj : Function.Injective L := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,hab,sub_self]
  have hdim : Module.finrank ℝ (ι→ℝ) = Module.finrank ℝ (Option κ→ℝ) := by
    simpa using hcard
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨LinearEquiv.ofBijective L ⟨hinj,hsurj⟩,fun _=>rfl⟩

/-- Barycentric halfspaces are exactly the convex hull of a nondegenerate
simplex, with a strictly feasible point and coordinate bound. -/
theorem simplex_halfspaces {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (hcard : Fintype.card ι = Fintype.card κ + 1)
    (v : ι→κ→ℝ) (hv : AffineIndependent ℝ v) :
    ∃ (A : Matrix ι κ ℝ) (b : ι→ℝ),
      A ≠ 0 ∧ CoordBounded (polytope A b) ∧ StrictPoint A b ∧
      polytope A b = convexHull ℝ (Set.range v) := by
  classical
  obtain ⟨E,hE⟩ := augLinearEquiv hcard v hv
  let L := (E.symm : (Option κ→ℝ) →ₗ[ℝ] (ι→ℝ)).toMatrix'
  let A : Matrix ι κ ℝ := fun i j => -L i (some j)
  let b : ι→ℝ := fun i => L i none
  have hcoord (x : κ→ℝ) (i : ι) :
      E.symm (augPoint x) i = b i - (A *ᵥ x) i := by
    have hL : L *ᵥ augPoint x = E.symm (augPoint x) := LinearMap.toMatrix'_mulVec _ _
    rw [← hL]
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,A,b,augPoint,neg_mul,Finset.sum_neg_distrib]
  have hbary (x : κ→ℝ) :
      x ∈ polytope A b ↔ ∃ w : ι→ℝ, (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ ∑ i,w i • v i = x := by
    constructor
    · intro hx
      let w := E.symm (augPoint x)
      have hw : augMatrix v *ᵥ w = augPoint x := by rw [← hE,E.apply_symm_apply]
      refine ⟨w,fun i=>?_,?_,?_⟩
      · change 0 ≤ E.symm (augPoint x) i
        rw [hcoord]
        exact sub_nonneg.mpr (hx i)
      · rw [← augMatrix_none v w,hw]
        rfl
      · funext j
        rw [← augMatrix_some v w j,hw]
        rfl
    · rintro ⟨w,hw,hs,hx⟩
      have ha : augMatrix v *ᵥ w = augPoint x := by
        funext j
        cases j with
        | none => rw [augMatrix_none,hs]; rfl
        | some j => rw [augMatrix_some,hx]; rfl
      have hW : w = E.symm (augPoint x) := E.injective (by rw [hE,ha,E.apply_symm_apply])
      intro i
      have hi := hw i
      rw [hW,hcoord] at hi
      exact sub_nonneg.mp hi
  have hbounded : CoordBounded (polytope A b) := by
    let R : ℝ := ∑ i,∑ j, |v i j|
    have hR (i : ι) (j : κ) : |v i j| ≤ R := by
      calc
        |v i j| ≤ ∑ j', |v i j'| :=
          Finset.single_le_sum (fun j' _=>abs_nonneg (v i j')) (Finset.mem_univ j)
        _ ≤ R := Finset.single_le_sum
          (fun i' _=>Finset.sum_nonneg (fun j' _=>abs_nonneg (v i' j'))) (Finset.mem_univ i)
    refine ⟨R,fun x hx j=>?_⟩
    obtain ⟨w,hw,hs,rfl⟩ := (hbary x).mp hx
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      |∑ i, w i * v i j| ≤ ∑ i, |w i * v i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i,w i*|v i j| := by simp [abs_mul,abs_of_nonneg (hw _)]
      _ ≤ ∑ i,w i*R := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hR i j) (hw i))
      _ = R := by rw [← Finset.sum_mul,hs,one_mul]
  have hstrict : StrictPoint A b := by
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (show 0<Fintype.card ι by omega)
    let w : ι→ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
    have hs : ∑ i,w i = 1 := by simp [w,hc.ne']
    let x := ∑ i,w i • v i
    have ha : augMatrix v *ᵥ w = augPoint x := by
      funext j
      cases j with
      | none => rw [augMatrix_none,hs]; rfl
      | some j => rw [augMatrix_some]; rfl
    have hW : w = E.symm (augPoint x) := E.injective (by rw [hE,ha,E.apply_symm_apply])
    refine ⟨x,fun i=>?_⟩
    have hi : 0 < w i := inv_pos.mpr hc
    rw [hW,hcoord] at hi
    linarith
  have hne : A ≠ 0 := by
    intro hz
    obtain ⟨z,hz'⟩ := hstrict
    obtain ⟨R,hR⟩ := hbounded
    have hall (x : κ→ℝ) : x ∈ polytope A b := by
      intro i
      rw [hz,Matrix.zero_mulVec]
      have h := hz' i
      rw [hz,Matrix.zero_mulVec] at h
      exact h.le
    let j : κ := Classical.choice inferInstance
    have h := hR (fun _=>|R|+1) (hall _) j
    simp only [abs_of_nonneg (by positivity : 0≤|R|+1)] at h
    linarith [le_abs_self R]
  refine ⟨A,b,hne,hbounded,hstrict,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨w,hw,hs,rfl⟩ := (hbary x).mp hx
    exact (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _=>hw i) hs
      (fun i _=>subset_convexHull ℝ _ ⟨i,rfl⟩)
  · apply convexHull_min
    · rintro x ⟨i,rfl⟩
      apply (hbary (v i)).mpr
      refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
      · intro j
        by_cases h : j=i
        · subst j; simp
        · simp [Pi.single_eq_of_ne h]
      · simp
      · simp
    · intro x hx y hy a b' ha hb' hab
      apply (hbary _).mpr
      obtain ⟨u,hu,hus,hux⟩ := (hbary x).mp hx
      obtain ⟨w,hw,hws,hwy⟩ := (hbary y).mp hy
      refine ⟨fun i=>a*u i+b'*w i,fun i=>add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb' (hw i)),?_,?_⟩
      · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hus,hws]
        simpa using hab
      · simp_rw [add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum,hux,hwy]

/-- Every actual Euclidean nondegenerate n-simplex (convex hull of n+1
affinely independent vertices) is similar to a proper section of the 2n-cube. -/
theorem every_vertex_simplex_cube {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hi : Fintype.card ι = d+2) (hk : Fintype.card κ = d+1)
    (v : ι→κ→ℝ) (hv : AffineIndependent ℝ v) :
    ∃ (Q : Matrix (Fin (2*(d+1))) κ ℝ) (δ : ℝ)
      (y : Fin (2*(d+1)) → ℝ),
      Qᵀ * Q = 1 ∧ 0 < δ ∧
      (∀ x, x ∈ convexHull ℝ (Set.range v) ↔ y + δ • (Q *ᵥ x) ∈ cube (Fin (2*(d+1)))) ∧
      ∃ x ∈ convexHull ℝ (Set.range v), ∀ i,
        0 < (y + δ • (Q *ᵥ x)) i ∧ (y + δ • (Q *ᵥ x)) i < 1 := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,b,hne,hbd,hstrict,heq⟩ := simplex_halfspaces (by omega) v hv
  rw [← heq]
  exact cube_universal_indexed hi hk A b hne hbd hstrict

end
end KleeSimilarity
