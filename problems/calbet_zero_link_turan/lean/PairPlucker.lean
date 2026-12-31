module
public import problems.calbet_zero_link_turan.lean.B3Core
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace SignedDaisies

open Matrix
open scoped Matrix

noncomputable section

/-- The maximal minor consisting of k common columns followed by a pair. -/
def pairDet {k : ℕ} (U : Fin k → Fin (k+2) → ZMod 3)
    (a b : Fin (k+2) → ZMod 3) : ZMod 3 :=
  Matrix.det (fun i j => Fin.append U ![a,b] j i)

private def pairMatrix {k : ℕ} (U : Fin k → Fin (k+2) → ZMod 3)
    (a b : Fin (k+2) → ZMod 3) : Matrix (Fin (k+2)) (Fin (k+2)) (ZMod 3) :=
  fun i j => Fin.append U ![a,b] j i

private theorem pairDet_factor {k : ℕ} (U : Fin k → Fin (k+2) → ZMod 3)
    (p q : Fin (k+2) → ZMod 3) (hpq : pairDet U p q ≠ 0) :
    ∃ (x y : (Fin (k+2) → ZMod 3) → ZMod 3),
      ∀ a b, pairDet U a b = pairDet U p q * (x a * y b - x b * y a) := by
  let B := pairMatrix U p q
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hpq
  have hinv := Matrix.nonsing_inv_mul B hB
  let T (a : Fin (k+2) → ZMod 3) := B⁻¹ *ᵥ a
  refine ⟨fun a => T a (Fin.natAdd k 0), fun a => T a (Fin.natAdd k 1), ?_⟩
  intro a b
  let M := pairMatrix U a b
  let N := B⁻¹ * M
  have hleft (i : Fin (k+2)) (j : Fin k) :
      N i (Fin.castAdd 2 j) = (1 : Matrix (Fin (k+2)) (Fin (k+2)) (ZMod 3)) i (Fin.castAdd 2 j) := by
    have hh := congrArg (fun A : Matrix (Fin (k+2)) (Fin (k+2)) (ZMod 3) =>
        A i (Fin.castAdd 2 j)) hinv
    change (B⁻¹ * B) i (Fin.castAdd 2 j) = _ at hh
    simpa [N, M, B, pairMatrix, Matrix.mul_apply] using hh
  have hright (i : Fin (k+2)) (j : Fin 2) :
      N i (Fin.natAdd k j) = (if j = 0 then T a i else T b i) := by
    fin_cases j <;> simp [N, M, pairMatrix, Matrix.mul_apply, T, Matrix.mulVec_apply, dotProduct]
  let R : Matrix (Fin k) (Fin 2) (ZMod 3) := fun i j =>
      if j = 0 then T a (Fin.castAdd 2 i) else T b (Fin.castAdd 2 i)
  let D : Matrix (Fin 2) (Fin 2) (ZMod 3) := fun i j =>
      if j = 0 then T a (Fin.natAdd k i) else T b (Fin.natAdd k i)
  have hblocks :
      N.submatrix (finSumFinEquiv : Fin k ⊕ Fin 2 ≃ Fin (k+2))
          (finSumFinEquiv : Fin k ⊕ Fin 2 ≃ Fin (k+2)) =
        Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) (ZMod 3)) R 0 D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [Matrix.submatrix_apply, hleft, Matrix.one_apply]
    · rw [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        hright, Matrix.fromBlocks_apply₁₂]
    · rw [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, hleft]
      have he : Fin.natAdd k i ≠ Fin.castAdd 2 j := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [he]
    · rw [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
        hright, Matrix.fromBlocks_apply₂₂]
  have hminor : N.det = T a (Fin.natAdd k 0) * T b (Fin.natAdd k 1) -
      T b (Fin.natAdd k 0) * T a (Fin.natAdd k 1) := by
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin k ⊕ Fin 2 ≃ Fin (k+2)) N,
      hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_two]
    simp [D]
  have hM : B * N = M := Matrix.mul_nonsing_inv_cancel_left B M hB
  change M.det = B.det * _
  rw [← hM, Matrix.det_mul, hminor]

/-- Grassmann--Plücker identity for the common-column, rank-two minors.
This is unconditional, including the case where every appended pair is singular. -/
theorem pair_plucker {k : ℕ} (U : Fin k → Fin (k+2) → ZMod 3)
    (a b c d : Fin (k+2) → ZMod 3) :
    pairDet U a b * pairDet U c d -
    pairDet U a c * pairDet U b d +
    pairDet U a d * pairDet U b c = 0 := by
  by_cases h : ∃ p q, pairDet U p q ≠ 0
  · obtain ⟨p,q,hpq⟩ := h
    obtain ⟨x,y,hxy⟩ := pairDet_factor U p q hpq
    rw [hxy a b, hxy c d, hxy a c, hxy b d, hxy a d, hxy b c]
    ring
  · push Not at h
    simp [h]

#print axioms pair_plucker

end
end SignedDaisies
