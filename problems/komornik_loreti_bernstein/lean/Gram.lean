module

public import problems.komornik_loreti_bernstein.lean.TotalPositivity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Gram matrices of totally positive kernels

Andréief's identity shows that the Gram matrix of two totally positive kernels has nonnegative
minors.  A symmetric matrix with nonnegative principal minors is positive semidefinite.
-/

@[expose] public section

namespace KomornikLoreti

open MeasureTheory Matrix Polynomial
open scoped BigOperators

/-- A real symmetric matrix with nonnegative principal minors is positive semidefinite. -/
lemma posSemidef_of_minors {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian)
    (h : ∀ s : Finset n, 0 ≤ (A.submatrix ((↑) : s → n) ((↑) : s → n)).det) : A.PosSemidef := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro i
  by_contra hi
  simp only [Pi.zero_apply, not_le] at hi
  set μ := hA.eigenvalues i
  set P : ℝ[X] := det (1 + (X : ℝ[X]) • A.map C) with hP
  have hcoeff : ∀ k, 0 ≤ P.coeff k := fun k => by
    rw [hP, coeff_det_one_add_X_smul_eq_sum_minors]
    exact Finset.sum_nonneg fun s _ => h s
  have h0 : P.coeff 0 = 1 := by
    rw [hP, coeff_det_one_add_X_smul_eq_sum_minors]
    simp
  have hpos : 0 < P.eval (-μ⁻¹) := by
    have ht : 0 ≤ -μ⁻¹ := by
      have := inv_lt_zero.2 hi
      linarith
    rw [eval_eq_sum_range, Finset.sum_range_succ']
    simp only [h0, pow_zero, mul_one]
    have : 0 ≤ ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (-μ⁻¹) ^ (k + 1) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hcoeff _) (pow_nonneg ht _)
    linarith
  have hev : P.eval (-μ⁻¹) = (1 + (-μ⁻¹) • A).det := by
    rw [hP, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    by_cases hab : a = b <;> simp [hab] <;> ring
  have hz : (1 + (-μ⁻¹) • A).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨hA.eigenvectorBasis i, ?_, ?_⟩
    · intro h1
      exact hA.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h1 j)
    · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hA.mulVec_eigenvectorBasis,
        smul_smul, neg_mul, inv_mul_cancel₀ hi.ne]
      simp
  rw [hev, hz] at hpos
  exact hpos.false

/-- Two totally positive kernels have determinants of equal sign for every choice of points. -/
lemma det_mul_det_nonneg {r : ℕ} (f g : Fin r → ℝ → ℝ)
    (hf : ∀ x : Fin r → ℝ, StrictMono x → 0 ≤ (Matrix.of fun i j => f j (x i)).det)
    (hg : ∀ x : Fin r → ℝ, StrictMono x → 0 ≤ (Matrix.of fun i j => g j (x i)).det)
    (x : Fin r → ℝ) :
    0 ≤ (Matrix.of fun i j => f j (x i)).det * (Matrix.of fun i j => g j (x i)).det := by
  by_cases hx : Function.Injective x
  · set σ := Tuple.sort x
    have hm : StrictMono (x ∘ σ) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
    have h1 := hf _ hm
    have h2 := hg _ hm
    have e : ∀ F : Fin r → ℝ → ℝ, (Matrix.of fun i j => F j ((x ∘ σ) i)).det =
        (Equiv.Perm.sign σ : ℤ) * (Matrix.of fun i j => F j (x i)).det := fun F => by
      rw [← Matrix.det_permute]
      rfl
    rw [e] at h1 h2
    have h3 := mul_nonneg h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] at h3 <;>
      simpa using h3
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hx
    have : (Matrix.of fun i j => f j (x i)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
    rw [this, zero_mul]

/-- Andréief's identity, in the form that gives the sign of the determinant. -/
lemma det_gram_nonneg {r : ℕ} (f g : Fin r → ℝ → ℝ)
    (hint : ∀ i j, Integrable fun x => f i x * g j x)
    (hf : ∀ x : Fin r → ℝ, StrictMono x → 0 ≤ (Matrix.of fun i j => f j (x i)).det)
    (hg : ∀ x : Fin r → ℝ, StrictMono x → 0 ≤ (Matrix.of fun i j => g j (x i)).det) :
    0 ≤ (Matrix.of fun i j => ∫ x, f i x * g j x).det := by
  set F : (Fin r → ℝ) → ℝ := fun x => (∏ i, f i (x i)) * (Matrix.of fun i j => g j (x i)).det
    with hF
  have hFe : ∀ x, F x = ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) *
      ∏ i, f i (x i) * g (σ i) (x i) := fun x => by
    rw [hF]
    simp only
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  have hterm : ∀ σ : Equiv.Perm (Fin r), Integrable fun x : Fin r → ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f i (x i) * g (σ i) (x i) := fun σ =>
    (Integrable.fintype_prod (f := fun i y => f i y * g (σ i) y) fun i => hint i (σ i)).const_mul _
  have hFint : Integrable F := by
    rw [funext hFe]
    exact integrable_finsetSum _ fun σ _ => hterm σ
  have h1 : (Matrix.of fun i j => ∫ x, f i x * g j x).det = ∫ x, F x := by
    rw [funext hFe, integral_finsetSum _ fun σ _ => hterm σ, ← Matrix.det_transpose,
      Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun i y => f i y * g (σ i) y)]
    rfl
  have h2 : ∀ σ : Equiv.Perm (Fin r), ∫ x, F x = ∫ x, F (x ∘ σ) := fun σ =>
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) σ).symm.integral_comp'
      F).symm
  have h2i : ∀ σ : Equiv.Perm (Fin r), Integrable fun x => F (x ∘ σ) := fun σ =>
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) σ).symm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hFint
  have h3 : ∀ x, ∑ σ : Equiv.Perm (Fin r), F (x ∘ σ) =
      (Matrix.of fun i j => f j (x i)).det * (Matrix.of fun i j => g j (x i)).det := fun x => by
    rw [Matrix.det_apply' (Matrix.of fun i j => f j (x i)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : (Matrix.of fun i j => g j ((x ∘ σ) i)).det =
        (Equiv.Perm.sign σ : ℤ) * (Matrix.of fun i j => g j (x i)).det := by
      rw [← Matrix.det_permute]
      rfl
    change (∏ i, f i (x (σ i))) * (Matrix.of fun i j => g j ((x ∘ σ) i)).det = _
    rw [this]
    simp only [Matrix.of_apply]
    ring
  have h4 : (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * ∫ x, F x = ∫ x : Fin r → ℝ,
      (Matrix.of fun i j => f j (x i)).det * (Matrix.of fun i j => g j (x i)).det := by
    simp_rw [← h3]
    rw [integral_finsetSum _ fun σ _ => h2i σ, ← Finset.sum_congr rfl fun σ _ => h2 σ]
    simp
  have h5 : 0 ≤ (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * ∫ x, F x := by
    rw [h4]
    exact integral_nonneg fun x => det_mul_det_nonneg f g hf hg x
  rw [h1]
  exact nonneg_of_mul_nonneg_right h5 (by exact_mod_cast Fintype.card_pos)

end KomornikLoreti
