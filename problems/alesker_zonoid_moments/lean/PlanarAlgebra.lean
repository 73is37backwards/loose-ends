module
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp

namespace AleskerMoment

noncomputable section

def linearForm {ι : Type*} [Fintype ι] (a : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ i, a i • X i

def CoeffPositive {ι : Type*} (P : MvPolynomial ι ℝ) : Prop :=
  ∀ c, 0 ≤ P.coeff c

theorem coeff_positive_signed_gap {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ i, |b i| ≤ a i) (m : ℕ) :
    CoeffPositive ((linearForm a)^m - (linearForm b)^m) := by
  classical
  intro c
  rw [coeff_sub, linearForm, linearForm,
    coeff_linearCombination_X_pow_of_fintype, coeff_linearCombination_X_pow_of_fintype]
  by_cases hc : c.sum (fun _ k => k) = m
  · rw [ite_eq_left hc, ite_eq_left hc]
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change (∏ i ∈ c.support, b i ^ c i) ≤ (∏ i ∈ c.support, a i ^ c i)
    calc
      _ ≤ |∏ i ∈ c.support, b i ^ c i| := le_abs_self _
      _ = ∏ i ∈ c.support, |b i| ^ c i := by
        rw [Finset.abs_prod]
        simp_rw [abs_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
        (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) _)
  · simp [hc]

theorem summation_parts {R : Type*} [CommRing R] (s x : ℕ → R) (N : ℕ) :
    (∑ i ∈ range (N+1), s i * (x (i+1)-x i)) =
      s N * x (N+1) - s 0*x 0 -
        ∑ i ∈ range N, (s (i+1)-s i)*x (i+1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
      rw [show N.succ+1=(N+1)+1 by omega, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring

theorem telescoping_differences {R : Type*} [Ring R] (s : ℕ → R) (N : ℕ) :
    (∑ i ∈ range N, (s (i+1)-s i)) = s N-s 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel

theorem summation_parts_closed {R : Type*} [CommRing R] (s x : ℕ → R)
    (N : ℕ) (T : R) (h0 : x 0=T) (hN : x (N+1)=T) :
    (∑ i ∈ range (N+1), s i * (x (i+1)-x i)) =
      ∑ i ∈ range N, (s (i+1)-s i)*(T-x (i+1)) := by
  rw [summation_parts, h0, hN, ← sub_mul, ← telescoping_differences s N,
    Finset.sum_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

theorem coeff_positive_mul_const {ι : Type*} (P : MvPolynomial ι ℝ)
    (hP : CoeffPositive P) {a : ℝ} (ha : 0 ≤ a) : CoeffPositive (C a * P) := by
  intro c
  rw [coeff_C_mul]
  exact mul_nonneg ha (hP c)

theorem coeff_positive_sum {ι : Type*} {J : Type*} (S : Finset J)
    (P : J → MvPolynomial ι ℝ) (hP : ∀ j ∈ S, CoeffPositive (P j)) :
    CoeffPositive (∑ j∈S, P j) := by
  intro c
  rw [coeff_sum]
  exact Finset.sum_nonneg fun j hj => hP j hj c

/-- The algebraic core of the planar boundary computation. The endpoint
conditions arise because the left and right extreme vertices have opposite
first coordinate and the degree m=2q+2 is even. Each interior signed vertex
has the same or smaller absolute coefficient as the positive endpoint form. -/
theorem planar_boundary_positive {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (b : ℕ → ι → ℝ) (s : ℕ → ℝ) (N m : ℕ)
    (habs : ∀ k i, |b k i| ≤ a i)
    (hs : ∀ i < N, s i ≤ s (i+1))
    (h0 : (linearForm (b 0))^m=(linearForm a)^m)
    (hN : (linearForm (b (N+1)))^m=(linearForm a)^m) :
    CoeffPositive (∑ i∈range (N+1), C (s i) *
      ((linearForm (b (i+1)))^m - (linearForm (b i))^m)) := by
  rw [summation_parts_closed (fun i => C (s i))
    (fun i => (linearForm (b i))^m) N ((linearForm a)^m) h0 hN]
  apply coeff_positive_sum
  intro i hi
  rw [← map_sub]
  exact coeff_positive_mul_const _ (coeff_positive_signed_gap a (b (i+1)) (habs _) m)
    (sub_nonneg.mpr (hs _ (mem_range.mp hi)))

end

#print axioms coeff_positive_signed_gap
#print axioms planar_boundary_positive

end AleskerMoment
