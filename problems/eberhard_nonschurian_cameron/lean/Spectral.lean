module

public import problems.eberhard_nonschurian_cameron.lean.JohnsonFusion
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

set_option warningAsError true
open scoped BigOperators Function
open LinearMap Module Module.End
namespace Cameron.Spectral

/-- A common eigenbasis for an arbitrary finite-dimensional commuting symmetric real
family, obtained by assembling orthonormal bases in its joint eigenspaces. -/
theorem joint_basis {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : α → E →ₗ[ℝ] E)
    (hs : ∀ i, (T i).IsSymmetric) (hc : Pairwise (Commute on T)) :
    ∃ (B : Basis (Fin (finrank ℝ E)) ℝ E)
      (χ : Fin (finrank ℝ E) → α → ℝ), ∀ i a, T a (B i) = χ i a • B i := by
  classical
  let V : (α → ℝ) → Submodule ℝ E := fun χ => ⨅ j, eigenspace (T j) (χ j)
  let s : Set E := ⋃ χ : α → ℝ, (V χ : Set E)
  have vs : Submodule.span ℝ s = ⊤ := by
    change Submodule.span ℝ (⋃ χ, (V χ : Set E)) = ⊤
    rw [Submodule.span_iUnion]; simp only [Submodule.span_eq]
    exact IsSymmetric.iSup_iInf_eq_top_of_commute hs hc
  have hdim : finrank ℝ (Submodule.span ℝ s) = finrank ℝ E := by rw [vs]; exact finrank_top _ _
  have hex : ∃ f : Fin (finrank ℝ E) → E, (∀ i, f i ∈ s) ∧
      Submodule.span ℝ (Set.range f) = ⊤ ∧ LinearIndependent ℝ f := by
    rw [← hdim]
    obtain ⟨f,hm,ht,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
    exact ⟨f,hm,ht.trans vs,hi⟩
  obtain ⟨f,hm,ht,hi⟩ := hex
  choose X hX using fun i => Set.mem_iUnion.mp (hm i)
  let B := Basis.mk hi ht.ge
  refine ⟨B,X,?_⟩
  intro i a
  simp only [B, Basis.mk_apply]
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hX i) a)

/-- Compress the rectangular table of separating characters to a square invertible
eigenmatrix by extracting a basis of its rows. -/
theorem square_characters {α J : Type*} [Fintype α] [DecidableEq α] [Fintype J]
    (p : α → α → α → ℝ) (χ : Matrix J α ℝ)
    (indep : LinearIndependent ℝ χ.col)
    (ht : ∀ i a b, (∑ j, χ i j * p a b j) = χ i a * χ i b) :
    ∃ M N : Matrix α α ℝ, N * M = 1 ∧
      ∀ i a b, (∑ j, M i j * p a b j) = M i a * M i b := by
  classical
  have hh : finrank ℝ (Submodule.span ℝ (Set.range χ.row)) = Fintype.card α := by
    rw [← χ.rank_eq_finrank_span_row, ← χ.rank_transpose]
    exact LinearIndependent.rank_matrix (M := χ.transpose) indep
  obtain ⟨f,hm,_,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range χ.row)
  let e : α ≃ Fin (finrank ℝ (Submodule.span ℝ (Set.range χ.row))) :=
    Fintype.equivFinOfCardEq hh.symm
  let M : Matrix α α ℝ := fun i => f (e i)
  have hi : LinearIndependent ℝ M.row := hl.comp _ e.injective
  have hu : IsUnit M := Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr hi)
  refine ⟨M,M⁻¹,M.nonsing_inv_mul (hu.map Matrix.detMonoidHom),?_⟩
  intro i a b
  obtain ⟨t,ht'⟩ := hm (e i)
  change (∑ j, f (e i) j * p a b j) = f (e i) a * f (e i) b
  rw [← ht']
  exact ht _ _ _

/-- The eigenmatrix premise holds from first principles for every real symmetric
commutative operator system with independent relation matrices; these are precisely
the linear algebra data furnished by a symmetric association scheme. -/
theorem characters_of_symmetric {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] [DecidableEq α] (T : α → E →ₗ[ℝ] E)
    (hs : ∀ i, (T i).IsSymmetric) (hc : Pairwise (Commute on T))
    (hlin : LinearIndependent ℝ T) (p : α → α → α → ℝ)
    (hp : ∀ a b, (T a).comp (T b) = ∑ t, p a b t • T t) :
    ∃ M N : Matrix α α ℝ, N * M = 1 ∧
      ∀ i a b, (∑ j, M i j * p a b j) = M i a * M i b := by
  classical
  obtain ⟨B,X,hX⟩ := joint_basis T hs hc
  let χ : Matrix (Fin (finrank ℝ E)) α ℝ := X
  apply square_characters p χ
  · apply Fintype.linearIndependent_iff.mpr
    intro f hf a
    apply Fintype.linearIndependent_iff.mp hlin f _ a
    apply B.ext
    intro i
    have h := congrFun hf i
    change (∑ j, f j • χ.col j) i = 0 at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    change (∑ j, f j • T j) (B i) = 0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hX, smul_smul, ← Finset.sum_smul]
    change (∑ j, f j * X i j) • B i = 0
    have h' : (∑ j, f j * X i j) = 0 := h
    rw [h', zero_smul]
  · intro i a b
    apply smul_left_injective ℝ (B.ne_zero i)
    have h := congrArg (fun F : E →ₗ[ℝ] E => F (B i)) (hp a b)
    simp only [comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, hX, map_smul, smul_smul, ← Finset.sum_smul] at h
    simpa [χ, mul_comm] using h.symm

end Cameron.Spectral

