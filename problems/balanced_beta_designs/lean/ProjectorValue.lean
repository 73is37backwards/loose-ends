module
public import problems.balanced_beta_designs.lean.QuotientSpectrum
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
theorem qpow_diag_inner {k R : ℕ} (n : ℕ) (hn : n<R) :
    (Q k R ^ n) ⟨n,by omega⟩ 0 = (n.factorial:ℚ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    let j : Fin (R+1) := ⟨n,by omega⟩
    rw [Finset.sum_eq_single j]
    · have hq : Q k R ⟨n+1,by omega⟩ j = ((n+1:ℕ):ℚ)^2 := by
        have h2 : n+1≠R := by omega
        simp [Q,j,h2]
      rw [hq,ih (by omega),Nat.factorial_succ]
      push_cast
      ring
    · intro l _ hl
      by_cases h : n<(l:ℕ)
      · rw [qpow_zero n h,mul_zero]
      · have hv : (l:ℕ) ≠ n := by
          intro h; exact hl (Fin.ext h)
        rw [q_far_zero (by change (l:ℕ)+1<n+1; omega),zero_mul]
    · simp
theorem qpow_diag_last {k R : ℕ} (hR : 0<R) :
    (Q k R ^ R) ⟨R,by omega⟩ 0 = (k:ℚ)*R*((R-1).factorial:ℚ)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [pow_succ',Matrix.mul_apply]
  let j : Fin (r+1+1) := ⟨r,by omega⟩
  rw [Finset.sum_eq_single j]
  · have hq : Q k (r+1) ⟨r+1,by omega⟩ j = (k:ℚ)*(r+1:ℕ) := by
      simp [Q,j]
    rw [hq, qpow_diag_inner r (by omega)]
    simp
  · intro l _ hl
    by_cases h : r<(l:ℕ)
    · rw [qpow_zero r h,mul_zero]
    · have hv : (l:ℕ) ≠ r := by
        intro h; exact hl (Fin.ext h)
      rw [q_far_zero (by change (l:ℕ)+1<r+1; omega),zero_mul]
  · simp
theorem q_poly_last_first {k R : ℕ} (hR : 0<R) {p : ℚ[X]}
    (hm : p.Monic) (hd : p.natDegree=R) :
    (Polynomial.aeval (Q k R) p) ⟨R,by omega⟩ 0 =
      (k:ℚ)*R*((R-1).factorial:ℚ)^2 := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [hd,Finset.sum_eq_single R]
  · rw [←hd,hm.coeff_natDegree,one_mul,hd,qpow_diag_last hR]
  · intro j hj hne
    rw [qpow_zero j (by have := Finset.mem_range.mp hj; change j<R; omega),mul_zero]
  · simp
end BalancedBeta
