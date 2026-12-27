module
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
def Q (k R : ℕ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  fun i j =>
    if (i:ℕ)=(j:ℕ) then
      if (i:ℕ)=R then (k:ℚ)^2-(k:ℚ)*R else 2*(i:ℚ)*((k:ℚ)-i)
    else if (j:ℕ)+1=(i:ℕ) then
      if (i:ℕ)=R then (k:ℚ)*R else (i:ℚ)^2
    else if (i:ℕ)+1=(j:ℕ) then ((k:ℚ)-i)^2 else 0
theorem q_far_zero {k R : ℕ} {i j : Fin (R+1)}
    (h : (j:ℕ)+1 < (i:ℕ)) : Q k R i j=0 := by
  simp [Q, show (i:ℕ)≠(j:ℕ) by omega, show (j:ℕ)+1≠(i:ℕ) by omega,
    show (i:ℕ)+1≠(j:ℕ) by omega]
theorem q_lower_pos {k R : ℕ} (hk : 0<k) {i j : Fin (R+1)}
    (h : (j:ℕ)+1=(i:ℕ)) : 0<Q k R i j := by
  have hn : (i:ℕ) ≠ (j:ℕ) := by omega
  have hi : (0:ℚ)<(i:ℚ) := by exact_mod_cast (show 0<(i:ℕ) by omega)
  have hkq : (0:ℚ)<(k:ℚ) := by exact_mod_cast hk
  unfold Q
  rw [ite_eq_right hn,ite_eq_left h]
  split_ifs with he
  · have hR : (0:ℚ)<(R:ℚ) := by exact_mod_cast (show 0<R by omega)
    positivity
  · positivity
theorem qpow_zero {k R : ℕ} (n : ℕ) {i : Fin (R+1)}
    (h : n<(i:ℕ)) : ((Q k R)^n) i 0 = 0 := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero]
    apply Matrix.one_apply_ne
    intro he
    rw [he] at h
    simp at h
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : n<(j:ℕ)
    · rw [ih hj,mul_zero]
    · rw [q_far_zero (by omega),zero_mul]
theorem qpow_diag_pos {k R : ℕ} (hk : 0<k) (n : ℕ)
    (hn : n≤R) : 0 < (Q k R ^ n) ⟨n,by omega⟩ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    let j : Fin (R+1) := ⟨n,by omega⟩
    rw [Finset.sum_eq_single j]
    · exact mul_pos (q_lower_pos hk (by simp [j])) (ih (by omega))
    · intro l _ hl
      by_cases h : n<(l:ℕ)
      · rw [qpow_zero n h,mul_zero]
      · have hv : (l:ℕ) ≠ n := by
          intro h; exact hl (Fin.ext h)
        rw [q_far_zero (by change (l:ℕ)+1<n+1; omega),zero_mul]
    · simp
theorem q_monic_nonzero_eval {k R : ℕ} (hk : 0<k) {p : ℚ[X]}
    (hm : p.Monic) (hd : p.natDegree≤R) :
    Polynomial.aeval (Q k R) p ≠ 0 := by
  intro h
  let i : Fin (R+1) := ⟨p.natDegree, by omega⟩
  have he := congrFun (congrFun h i) (0:Fin (R+1))
  rw [Polynomial.aeval_eq_sum_range] at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at he
  rw [Finset.sum_eq_single p.natDegree] at he
  · rw [hm.coeff_natDegree,one_mul] at he
    exact (ne_of_gt (qpow_diag_pos hk _ hd)) he
  · intro j hj hne
    rw [qpow_zero j (by simp only [i]; have := Finset.mem_range.mp hj; omega),mul_zero]
  · simp
end BalancedBeta
