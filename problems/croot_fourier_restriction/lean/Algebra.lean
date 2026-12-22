module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section

theorem unit_sub_sq (z : ℂ) (hz : ‖z‖=1) :
    ‖1-z‖^2 = 2-2*z.re := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at h
  simp at *
  nlinarith

theorem unit_pair_bound (z : ℂ) (hz : ‖z‖=1) :
    ‖1-z‖*‖1-z^2‖ ≤ (7/2:ℝ) := by
  have h1 := unit_sub_sq z hz
  have hz2 : ‖z^2‖=1 := by simp [norm_pow,hz]
  have h2 := unit_sub_sq (z^2) hz2
  have h := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at h
  have hr : (z^2).re = 2*z.re^2-1 := by
    rw [pow_two,Complex.mul_re]
    nlinarith
  rw [hr] at h2
  have hle1 : ‖1-z‖ ≤ 2 := by
    calc ‖1-z‖ ≤ ‖(1:ℂ)‖+‖z‖ := norm_sub_le _ _
         _ = 2 := by rw [hz,norm_one]; norm_num
  have hle2 : ‖1-z^2‖ ≤ 2 := by
    calc ‖1-z^2‖ ≤ ‖(1:ℂ)‖+‖z^2‖ := norm_sub_le _ _
         _ = 2 := by rw [hz2,norm_one]; norm_num
  have hn1 := norm_nonneg (1-z)
  have hn2 := norm_nonneg (1-z^2)
  have hsq1 : ‖1-z‖^2 ≤ 4 := by nlinarith
  have hsq2 : ‖1-z^2‖^2 ≤ 4 := by nlinarith
  have hp : (‖1-z‖*‖1-z^2‖)^2≤12 := by
    rw [mul_pow]
    by_cases hr : -1/2 ≤ z.re
    · have hsmall : ‖1-z‖^2≤3 := by linarith
      exact (mul_le_mul hsmall hsq2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
    · have hsmall : ‖1-z^2‖^2≤3 := by nlinarith
      exact (mul_le_mul hsq1 hsmall (sq_nonneg _) (by norm_num)).trans (by norm_num)
  nlinarith [mul_nonneg hn1 hn2]

theorem binary_product_bound (m : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖∏ j∈range (2*m), (1-z^(2^j))‖ ≤ (7/2:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,prod_range_succ,prod_range_succ,
      norm_mul,norm_mul,pow_succ]
    have hunit : ‖z^(2^(2*m))‖=1 := by simp [norm_pow,hz]
    have hb := unit_pair_bound _ hunit
    rw [← pow_mul,← pow_succ] at hb
    rw [mul_assoc]
    exact mul_le_mul ih hb (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg (by norm_num) m)

theorem binary_product_expand (d : ℕ) (z : ℂ) :
    ∏ j : Fin d, (1-z^(2^(j:ℕ))) =
      ∑ b : Fin d→Bool, ∏ j : Fin d, (if b j then -z^(2^(j:ℕ)) else 1) := by
  classical
  rw [← Fintype.prod_sum (κ:=fun _ : Fin d => Bool) (fun j b => if b then -z^(2^(j:ℕ)) else 1)]
  apply prod_congr rfl
  intro j hj
  rw [Fintype.sum_bool]
  simp
  ring

theorem binary_factor (d : ℕ) (z : ℂ) (b : Fin d→Bool) :
    (∏ j : Fin d, (if b j then -z^(2^(j:ℕ)) else 1)) =
      (-1:ℂ)^((univ.filter fun j => b j=true).card) *
        z^(∑ j : Fin d, if b j then 2^(j:ℕ) else 0) := by
  classical
  have h : ∀ j : Fin d, (if b j then -z^(2^(j:ℕ)) else 1) =
        (if b j then (-1:ℂ) else 1) * z^(if b j then 2^(j:ℕ) else 0) := by
    intro j
    cases b j <;> simp
  simp_rw [h,prod_mul_distrib,prod_pow_eq_pow_sum]
  congr 1
  rw [← prod_filter (p:=fun j : Fin d => b j=true) (f:=fun _ => (-1:ℂ))]
  simp

#print axioms unit_pair_bound
#print axioms binary_product_bound
#print axioms binary_factor
end
end CrootRestriction

