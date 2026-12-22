module

public import problems.pure_sparse_gapsets_growth.lean.DominantAsymptotic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open PowerSeries
open scoped PowerSeries
namespace GapsetGrowth

noncomputable def P : ℝ⟦X⟧ := PowerSeries.mk (fun n => (pell n : ℝ))
noncomputable def F : ℝ⟦X⟧ := PowerSeries.mk (fun n => (Nat.fib n : ℝ))

@[simp] theorem coeff_P (n : ℕ) : coeff n P = (pell n:ℝ) := PowerSeries.coeff_mk _ _
@[simp] theorem coeff_F (n : ℕ) : coeff n F = (Nat.fib n:ℝ) := PowerSeries.coeff_mk _ _

theorem pell_series_recurrence : P - 2*X*P - X^2*P = X := by
  rw [show P - 2*X*P - X^2*P = P-(X*P+X*P)-X^2*P by ring]
  apply PowerSeries.ext
  intro n
  simp only [map_sub,map_add]
  cases n with
  | zero => simp [PowerSeries.coeff_X_pow_mul']
  | succ n =>
    cases n with
    | zero => norm_num [PowerSeries.coeff_X_pow_mul']
    | succ n =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
      simp only [show 2≤n+1+1 by omega,ite_true,
        show n+1+1-2=n by omega,coeff_P,PowerSeries.coeff_X,show n+1+1 ≠ 1 by omega,ite_false]
      change (pell (n+2):ℝ)-((pell (n+1):ℝ)+(pell (n+1):ℝ))-(pell n:ℝ)=0
      rw [pell_next,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem fib_series_recurrence : F-X*F-X^2*F=X := by
  apply PowerSeries.ext
  intro n
  simp only [map_sub]
  cases n with
  | zero => simp [PowerSeries.coeff_X_pow_mul']
  | succ n =>
    cases n with
    | zero => norm_num [PowerSeries.coeff_X_pow_mul']
    | succ n =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
      simp only [show 2≤n+1+1 by omega,ite_true,
        show n+1+1-2=n by omega,coeff_F,PowerSeries.coeff_X,show n+1+1 ≠ 1 by omega,ite_false]
      change (Nat.fib (n+2):ℝ)-(Nat.fib (n+1):ℝ)-(Nat.fib n:ℝ)=0
      rw [Nat.fib_add_two,Nat.cast_add]
      ring

theorem series_product_identity : P*F=P-F := by
  have hp := congrArg (fun z : ℝ⟦X⟧ => z*F) pell_series_recurrence
  have hf := congrArg (fun z : ℝ⟦X⟧ => z*P) fib_series_recurrence
  have hx : (X:ℝ⟦X⟧)*(P*F)=X*(P-F) := by
    linear_combination hf-hp
  exact PowerSeries.X_pow_mul_injective (k := 1) (by simpa using hx)

/-- Generating function product for the singleton morphology.
The lower part has coefficients of (1+X)P, and the upper tail of 1+XF. -/
theorem singleton_series_identity : (1+X)*P*(1+X*F)=2*P-F := by
  calc
    _ = (1+X)*P+(X+X^2)*(P*F) := by ring
    _ = (1+X)*P+(X+X^2)*(P-F) := by rw [series_product_identity]
    _ = 2*P-F := by
      linear_combination -pell_series_recurrence+fib_series_recurrence

theorem singleton_series_coeff (n : ℕ) :
    coeff n ((1+X)*P*(1+X*F)) = (singletonCoeff n : ℝ) := by
  rw [singleton_series_identity,two_mul,map_sub,map_add,coeff_P,coeff_F,singletonCoeff_cast]
  ring

#print axioms singleton_series_coeff
end GapsetGrowth
