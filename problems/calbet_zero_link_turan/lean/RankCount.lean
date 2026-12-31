module
public import problems.calbet_zero_link_turan.lean.DensityBound
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
@[expose] public section

namespace SignedDaisies
open Finset Matrix
open scoped BigOperators
noncomputable section

/-- Nonsingular square matrices over a field are precisely units. -/
def nonsingularEquivGL (r : ℕ) :
    {M : Matrix (Fin r) (Fin r) (ZMod 3) // Matrix.det M ≠ 0} ≃
      Matrix.GeneralLinearGroup (Fin r) (ZMod 3) where
  toFun M := GeneralLinearGroup.mkOfDetNeZero M.1 M.2
  invFun g := ⟨g.val,GeneralLinearGroup.det_ne_zero g⟩
  left_inv M := by
    apply Subtype.ext
    simp
  right_inv g := by
    apply Units.ext
    simp

theorem nonsingular_card (r : ℕ) :
    Fintype.card {M : Matrix (Fin r) (Fin r) (ZMod 3) // Matrix.det M ≠ 0} =
      ∏ i : Fin r, (3^r-3^i.val) := by
  have hc:=Nat.card_congr (nonsingularEquivGL r)
  rw [Matrix.card_GL_field, Nat.card_eq_fintype_card, ZMod.card] at hc
  exact hc

theorem matrix_card (r : ℕ) :
    Fintype.card (Matrix (Fin r) (Fin r) (ZMod 3)) = 3^(r*r) := by
  change Fintype.card (Fin r → Fin r → ZMod 3) = _
  simp [ZMod.card, ←pow_mul]

private theorem factor_rank_count {r i : ℕ} (hi : i < r) :
    ((3^r - 3^i : ℕ):ℝ) = (3:ℝ)^r * (1-(1/3:ℝ)^(r-i)) := by
  rw [Nat.cast_sub (pow_le_pow_right' (by norm_num : 1≤(3:ℕ)) hi.le)]
  push_cast
  have hpow : (3:ℝ)^r=(3:ℝ)^i*(3:ℝ)^(r-i) := by
    rw [←pow_add,Nat.add_sub_of_le hi.le]
  rw [hpow,div_pow,one_pow]
  field_simp

/-- Discharge the finite-field full-rank count entirely from Mathlib's
cardinality of the general linear group, with no counting premise. -/
theorem full_rank_count : FullRankCountInput := by
  intro r
  rw [nonsingular_card,matrix_card,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => ((3^r-3^i : ℕ):ℝ)) r]
  calc
    _ = ∏ i ∈ range r, (3:ℝ)^r*(1-(1/3:ℝ)^(r-i)) := by
      apply prod_congr rfl
      intro i hi
      exact factor_rank_count (mem_range.mp hi)
    _ = (3:ℝ)^(r*r) * ∏ i ∈ range r, (1-(1/3:ℝ)^(r-i)) := by
      rw [prod_mul_distrib]
      simp [←pow_mul]
    _ = (3:ℝ)^(r*r)*fullRankFraction r := by
      unfold fullRankFraction
      congr 1
      rw [←prod_range_reflect (fun j=>1-(1/3:ℝ)^(j+1)) r]
      apply prod_congr rfl
      intro i hi
      have hir:=mem_range.mp hi
      rw [show r-1-i+1=r-i by omega]

end
#print axioms full_rank_count
end SignedDaisies
