module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix

def stack {ι κ τ : Type*} (A : Matrix ι τ ℝ) (B : Matrix κ τ ℝ) : Matrix (ι ⊕ κ) τ ℝ := Sum.elim A B

/-- An arbitrary nonzero rectangular real matrix with `d+1` columns admits
an orthonormal-column dilation after positive scaling, using only `d`
additional rows. -/
theorem frameCompletion {d : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin (d+1)) ℝ) (hne : A ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : Matrix (Fin d) (Fin (d+1)) ℝ,
      (stack (c • A) B)ᵀ * stack (c • A) B = 1 := by
  classical
  let G := Aᴴ * A
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self A
  let e := hG.isHermitian.eigenvalues
  have epos (i) : 0 ≤ e i := hG.eigenvalues_nonneg i
  have hGne : G ≠ 0 := by
    intro H
    exact hne (conjTranspose_mul_self_eq_zero.mp H)
  have he : e ≠ 0 := fun h => hGne (hG.isHermitian.eigenvalues_eq_zero_iff.mp h)
  obtain ⟨i0,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d+1))) e Finset.univ_nonempty
  have hmax' (i) : e i ≤ e i0 := hmax i (Finset.mem_univ _)
  have htop : 0 < e i0 := by
    by_contra! h
    apply he
    funext i
    exact le_antisymm ((hmax' i).trans h) (epos i)
  let c := (Real.sqrt (e i0))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 htop)
  have hsq : c^2 * e i0 = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt htop.le, inv_mul_cancel₀ (ne_of_gt htop)]
  let t (i : Fin (d+1)) : ℝ := 1 - c^2*e i
  have ht (i) : 0 ≤ t i := by
    have H := mul_le_mul_of_nonneg_left (hmax' i) (sq_nonneg c)
    unfold t
    rw [hsq] at H
    exact sub_nonneg.mpr H
  have ht0 : t i0 = 0 := by simp [t,hsq]
  let U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := hG.isHermitian.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have spec : G = U * diagonal e * Uᵀ := by
    simpa only [U,e,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hG.isHermitian.spectral_theorem
  let B : Matrix (Fin d) (Fin (d+1)) ℝ := fun i j => Real.sqrt (t (i0.succAbove i)) * U j (i0.succAbove i)
  refine ⟨c,hc,B,?_⟩
  have hstack : (stack (c • A) B)ᵀ * stack (c • A) B = (c • A)ᵀ * (c • A) + Bᵀ * B := by
    ext j k
    change (∑ i : ι ⊕ Fin d, stack (c • A) B i j * stack (c • A) B i k) =
      (∑ i : ι, (c • A) i j * (c • A) i k) + ∑ i : Fin d, B i j * B i k
    rw [Fintype.sum_sum_type]
    rfl
  rw [hstack]
  ext j k
  have hB : (Bᵀ * B) j k = ∑ i : Fin (d+1), t i * (U j i * U k i) := by
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [ht0,zero_mul,zero_add]
    change (∑ i : Fin d, B i j * B i k) = _
    simp only [B]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (Real.sqrt (t (i0.succAbove i)) * U j (i0.succAbove i)) * (Real.sqrt (t (i0.succAbove i)) * U k (i0.succAbove i)) =
          (Real.sqrt (t (i0.succAbove i)))^2 * (U j (i0.succAbove i)*U k (i0.succAbove i)) := by ring
      _ = _ := by rw [Real.sq_sqrt (ht _)]
  have hA : (((c • A)ᵀ) * (c • A)) j k = c^2 * G j k := by
    simp only [G,Matrix.mul_apply, Matrix.transpose_apply,Matrix.conjTranspose_apply,star_trivial,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hGentry : G j k = ∑ i : Fin (d+1), e i * (U j i*U k i) := by
    rw [spec]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,Matrix.mul_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hUUentry : (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) j k =
      ∑ i : Fin (d+1), U j i*U k i := by rw [← hUU]; rfl
  rw [Matrix.add_apply,hA,hB,hGentry,hUUentry,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [t]
  ring

end KleeSimilarity
