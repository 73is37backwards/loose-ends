module

public import problems.pure_sparse_gapsets_growth.lean.DominantSeries

@[expose] public section

open PowerSeries Finset
open scoped PowerSeries
namespace GapsetGrowth

noncomputable def lowerFinite (k : ℕ) : ℝ⟦X⟧ :=
  X*(1+X)*∑ r∈range k,(2*X+X^2)^r
noncomputable def upperFinite (k : ℕ) : ℝ⟦X⟧ :=
  1+X^2*∑ r∈range k,(X+X^2)^r

theorem pell_geometric (k:ℕ) :
    P=X*(∑ r∈range k,(2*X+X^2)^r)+P*(2*X+X^2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ (2*X+X^2 : ℝ⟦X⟧) k]
    calc
      P = X*(∑ r∈range k,(2*X+X^2)^r)+P*(2*X+X^2)^k := ih
      _ = _ := by
        linear_combination (2*X+X^2)^k*pell_series_recurrence

theorem fib_geometric (k:ℕ) :
    F=X*(∑ r∈range k,(X+X^2)^r)+F*(X+X^2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ (X+X^2 : ℝ⟦X⟧) k]
    calc
      F = X*(∑ r∈range k,(X+X^2)^r)+F*(X+X^2)^k := ih
      _ = _ := by
        linear_combination (X+X^2)^k*fib_series_recurrence

theorem lower_expansion (k:ℕ) :
    (1+X)*P=lowerFinite k + X^k*((1+X)*P*(2+X)^k) := by
  unfold lowerFinite
  have h := pell_geometric k
  have ht : (2*X+X^2:ℝ⟦X⟧)^k = X^k*(2+X)^k := by
    rw [show (2*X+X^2:ℝ⟦X⟧)=X*(2+X) by ring,mul_pow]
  rw [ht] at h
  linear_combination (1+X)*h

theorem upper_expansion (k:ℕ) :
    1+X*F=upperFinite k + X^k*(X*F*(1+X)^k) := by
  unfold upperFinite
  have h := fib_geometric k
  have ht : (X+X^2:ℝ⟦X⟧)^k=X^k*(1+X)^k := by
    rw [show (X+X^2:ℝ⟦X⟧)=X*(1+X) by ring,mul_pow]
  rw [ht] at h
  linear_combination X*h

/-- Each n-th coefficient is exactly captured by a finite collection of
lower matching blocks and upper binary positions, with cutoffs > n. -/
theorem singleton_coeff_finite (k n:ℕ) (hn:n<k) :
    coeff n (lowerFinite k * upperFinite k) = (singletonCoeff n : ℝ) := by
  have he := singleton_series_coeff n
  rw [lower_expansion k,upper_expansion k] at he
  let L := (1+X)*P*(2+X)^k
  let U := X*F*(1+X)^k
  change coeff n ((lowerFinite k+X^k*L)*(upperFinite k+X^k*U))=_ at he
  rw [show (lowerFinite k+X^k*L)*(upperFinite k+X^k*U)
      =lowerFinite k*upperFinite k+ X^k*(lowerFinite k*U+L*upperFinite k+X^k*(L*U)) by ring,
      map_add,PowerSeries.coeff_X_pow_mul',ite_eq_right (not_le_of_gt hn),add_zero] at he
  exact he

theorem lowerFinite_parity (k:ℕ) :
    (∑ r∈range k,(X*(2*X+X^2)^r+X^2*(2*X+X^2)^r))=lowerFinite k := by
  unfold lowerFinite
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  ring

theorem upperFinite_tail (k:ℕ) :
    1+∑ d∈range k,X^2*(X+X^2)^d=upperFinite k := by
  unfold upperFinite
  rw [mul_sum]

#print axioms singleton_coeff_finite
end GapsetGrowth
