module

public import problems.pure_sparse_gapsets_growth.lean.DominantFiniteSeries
public import problems.pure_sparse_gapsets_growth.lean.Encoding

@[expose] public section

open Finset PowerSeries
open scoped PowerSeries
namespace GapsetGrowth

noncomputable def lowerFactor (v:ℕ) : ℝ⟦X⟧ :=
  X^(1+Param.midpoint v)*(2*X+X^2)^((v-1)/2)

noncomputable def upperFactor (d:ℕ) : ℝ⟦X⟧ :=
  if d=0 then 1 else X^2*(X+X^2)^(d-1)

theorem lowerFactor_odd (r:ℕ) : lowerFactor (2*r+1) = X*(2*X+X^2)^r := by
  simp [lowerFactor,Param.midpoint]

theorem lowerFactor_even (r:ℕ) : lowerFactor (2*r+2) = X^2*(2*X+X^2)^r := by
  have ha : (2*r+2-1)/2=r := by omega
  have hb : (2*r+2)%2=0 := by omega
  rw [lowerFactor,Param.midpoint,ite_eq_left hb,ha]

theorem lower_sum_parity (k:ℕ) :
    (∑ v∈range (2*k),lowerFactor (v+1)) =
      ∑ r∈range k,(X*(2*X+X^2)^r+X^2*(2*X+X^2)^r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, sum_range_succ,sum_range_succ,ih,sum_range_succ]
    rw [show 2*k+1+1=2*k+2 by omega,lowerFactor_odd,lowerFactor_even]
    ring

theorem lowerFactor_sum (k:ℕ) :
    (∑ v : Fin (2*k),lowerFactor (v.val+1))=lowerFinite k := by
  rw [Fin.sum_univ_eq_sum_range (fun v : ℕ => lowerFactor (v+1)),lower_sum_parity,lowerFinite_parity]

theorem upperFactor_sum (k:ℕ) :
    (∑ d:Fin (k+1),upperFactor d.val)=upperFinite k := by
  rw [Fin.sum_univ_eq_sum_range upperFactor,Finset.sum_range_succ']
  simp [upperFactor,upperFinite,mul_sum,add_comm]

theorem grid_factor_sum (k:ℕ) :
    (∑ v:Fin (2*k),∑ d:Fin (k+1),lowerFactor (v.val+1)*upperFactor d.val)
      =lowerFinite k*upperFinite k := by
  rw [←sum_mul_sum,lowerFactor_sum,upperFactor_sum]

end GapsetGrowth
