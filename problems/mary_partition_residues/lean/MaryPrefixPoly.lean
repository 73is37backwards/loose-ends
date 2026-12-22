module

public import problems.mary_partition_residues.lean.MaryPrefixSquare
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace EvenAry
open Polynomial Finset
open scoped Polynomial

/-- Reversed binomial polynomial transform of a sequence prefix. -/
def PolyPrefix (B : ℕ → ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | t+1 => (1+X)*PolyPrefix B t+C (B t : ℤ)

theorem polyPrefix_sum (B : ℕ → ℕ) (t : ℕ) :
    PolyPrefix B t = ∑ j ∈ range t, C (B j : ℤ)*(1+X)^(t-1-j) := by
  induction t with
  | zero => simp [PolyPrefix]
  | succ t ih =>
    rw [PolyPrefix,ih,sum_range_succ,mul_sum]
    simp only [Nat.succ_sub_one,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show t-j=t-1-j+1 by omega,pow_succ]
    ring

/-- Polynomial for a digit's arithmetic progression of coefficients. -/
def digitA : ℕ → ℤ[X]
  | 0 => 0
  | r+1 => (1+X)*digitA r+C (r+1 : ℤ)

/-- Polynomial for a digit's constant block of coefficients. -/
def digitD : ℕ → ℤ[X]
  | 0 => 0
  | r+1 => (1+X)*digitD r+1

def digitY (m : ℕ) : ℤ[X] := (1+X)^m-1

theorem polyPrefix_second (B : ℕ → ℕ) (t : ℕ) :
    X * PolyPrefix (Prefix B) t = PolyPrefix B t - C (Prefix B t : ℤ) := by
  induction t with
  | zero => simp [PolyPrefix,Prefix]
  | succ t ih =>
    rw [PolyPrefix,PolyPrefix,prefix_succ]
    push_cast
    rw [map_add]
    calc
      X*((1+X)*PolyPrefix (Prefix B) t+C (Prefix B t : ℤ)) =
          (1+X)*(X*PolyPrefix (Prefix B) t)+X*C (Prefix B t : ℤ) := by ring
      _ = _ := by rw [ih]; ring

variable {m : ℕ} {B : ℕ → ℕ}
variable (hm : 2 ≤ m)
variable (hstep : ∀ t, B (t+1) = B t + B ((t+1)/m))
include hm hstep

theorem polyPrefix_digit (t r : ℕ) (hr : r ≤ m) :
    PolyPrefix B (m*t+r) = (1+X)^r*PolyPrefix B (m*t) +
      C (B t : ℤ)*digitA r+C ((m*Prefix B t : ℕ) : ℤ)*digitD r := by
  induction r with
  | zero => simp [digitA,digitD]
  | succ r ih =>
    rw [show m*t+(r+1)=m*t+r+1 by omega,PolyPrefix,
        digit hm hstep t r (by omega),ih (by omega),digitA,digitD,pow_succ]
    push_cast
    rw [map_add,map_mul,map_mul]
    ring

omit hm hstep
theorem digitA_sum (r : ℕ) :
    digitA r = ∑ j ∈ range r, C (j+1 : ℤ)*(1+X)^(r-1-j) := by
  induction r with
  | zero => simp [digitA]
  | succ r ih =>
    rw [digitA,ih,sum_range_succ,mul_sum]
    simp only [Nat.succ_sub_one,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show r-j=r-1-j+1 by omega,pow_succ]
    ring

theorem digitD_sum (r : ℕ) :
    digitD r = ∑ j ∈ range r, (1+X)^(r-1-j) := by
  induction r with
  | zero => simp [digitD]
  | succ r ih =>
    rw [digitD,ih,sum_range_succ,mul_sum]
    simp only [Nat.succ_sub_one,Nat.sub_self,pow_zero]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show r-j=r-1-j+1 by omega,pow_succ]
    ring

include hm hstep
theorem polyPrefix_block (t : ℕ) :
    PolyPrefix B (m*t) =
      digitA m * (PolyPrefix B t).comp (digitY m) +
      C (m : ℤ)*digitD m * (PolyPrefix (Prefix B) t).comp (digitY m) := by
  induction t with
  | zero => simp [PolyPrefix]
  | succ t ih =>
    rw [Nat.mul_succ,polyPrefix_digit hm hstep t m (by omega),ih,
        PolyPrefix,PolyPrefix]
    simp only [add_comp,mul_comp,C_comp,one_comp,X_comp,digitY]
    push_cast
    rw [map_mul]
    ring

omit hm hstep

theorem digitY_factor (m : ℕ) : digitY m = X*digitD m := by
  induction m with
  | zero => simp [digitY,digitD]
  | succ m ih =>
    rw [digitY,pow_succ,digitD]
    have ih' : (1+X : ℤ[X])^m = X*digitD m+1 := by
      unfold digitY at ih
      rw [← ih]
      ring
    rw [ih']
    ring

theorem digitD_coeff_zero (m : ℕ) : (digitD m).coeff 0 = (m : ℤ) := by
  induction m with
  | zero => simp [digitD]
  | succ m ih =>
    rw [digitD,coeff_add,mul_coeff_zero,coeff_add,ih]
    simp

theorem digitA_coeff_zero (m : ℕ) : (digitA m).coeff 0 = (tri m : ℤ) := by
  induction m with
  | zero => simp [digitA,tri]
  | succ m ih =>
    rw [digitA,coeff_add,mul_coeff_zero,coeff_add,ih,tri]
    simp

theorem polyPrefix_coeff_zero (B : ℕ → ℕ) (t : ℕ) :
    (PolyPrefix B t).coeff 0 = (Prefix B t : ℤ) := by
  induction t with
  | zero => simp [PolyPrefix,Prefix]
  | succ t ih =>
    rw [PolyPrefix,coeff_add,mul_coeff_zero,coeff_add,ih,prefix_succ]
    simp

/-- Linear zero-digit transform on prefix polynomials. -/
def polyZero (m : ℕ) (p : ℤ[X]) : ℤ[X] :=
  C (m : ℤ) * (p.comp (digitY m)).divX + digitA m * p.comp (digitY m)

theorem divX_X_mul_int (p : ℤ[X]) : (X*p).divX = p := by
  ext n
  rw [coeff_divX,coeff_X_mul]

include hm hstep
theorem polyPrefix_zero (t : ℕ) :
    PolyPrefix B (m*t) = polyZero m (PolyPrefix B t) := by
  have heq : X * (digitD m * (PolyPrefix (Prefix B) t).comp (digitY m)) =
      (PolyPrefix B t).comp (digitY m) - C (Prefix B t : ℤ) := by
    have hc := congrArg (fun p : ℤ[X] => p.comp (digitY m))
      (polyPrefix_second B t)
    simp only [mul_comp,X_comp,sub_comp,C_comp] at hc
    calc
      _ = digitY m * (PolyPrefix (Prefix B) t).comp (digitY m) := by
        rw [← mul_assoc, ← digitY_factor]
      _ = _ := hc
  have hd : digitD m * (PolyPrefix (Prefix B) t).comp (digitY m) =
      ((PolyPrefix B t).comp (digitY m)).divX := by
    have hc := congrArg Polynomial.divX heq
    rw [divX_X_mul_int] at hc
    have hsub : ((PolyPrefix B t).comp (digitY m) - C (Prefix B t : ℤ)).divX =
        ((PolyPrefix B t).comp (digitY m)).divX := by
      ext n
      simp [coeff_divX]
    exact hc.trans hsub
  rw [polyPrefix_block hm hstep,polyZero,mul_assoc,hd,add_comm]

end EvenAry
