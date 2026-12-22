module

public import problems.pure_sparse_gapsets_growth.lean.GridCoefficient
public import problems.pure_sparse_gapsets_growth.lean.GridPolynomials
public import problems.pure_sparse_gapsets_growth.lean.SingletonWeight

@[expose] public section

open Finset PowerSeries
open scoped PowerSeries
namespace GapsetGrowth

theorem singletonParams_card (n:ℕ) : (singletonParams n).card=singletonCoeff n := by
  classical
  let inst : ∀ (v:Fin (2*(n+1))) (d:Fin (n+1)), Fintype (GridFibre (v.val+1) d.val) :=
    fun v d => Param.singletonFintype (v.val+1) d.val (by omega)
  have hg := singleton_grid_coeff n
  have he : (∑ v:Fin (2*(n+1)),∑ d:Fin (n+1),
        ∑ p : GridFibre (v.val+1) d.val,(X:ℝ⟦X⟧)^p.val.weight) =
      lowerFinite (n+1)*upperFinite n := by
    change (∑ v:Fin (2*(n+1)),∑ d:Fin (n+1),
      Param.singleton_weight_sum (X:ℝ⟦X⟧) (v.val+1) d.val (by omega)) = _
    simp_rw [Param.singleton_weight_sum_series]
    -- The fibre factors are exactly lowerFactor and upperFactor.
    change (∑ v:Fin (2*(n+1)),∑ d:Fin (n+1),
        lowerFactor (v.val+1)*upperFactor d.val) = _
    rw [←sum_mul_sum,lowerFactor_sum,upperFactor_sum]
  have hU : upperFinite (n+1)=upperFinite n + X^(n+2)*(1+X)^n := by
    unfold upperFinite
    rw [sum_range_succ,mul_add,show (X+X^2:ℝ⟦X⟧)^n=X^n*(1+X)^n by
        rw [show (X+X^2:ℝ⟦X⟧)=X*(1+X) by ring,mul_pow],pow_add]
    ring
  have hh := singleton_coeff_finite (n+1) n (by omega)
  rw [hU,mul_add,map_add,show lowerFinite (n+1)*(X^(n+2)*(1+X)^n) =
      X^(n+2)*(lowerFinite (n+1)*(1+X)^n) by ring,
      PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega : ¬n+2≤n),add_zero] at hh
  rw [he,hh] at hg
  exact_mod_cast hg.symm

#print axioms singletonParams_card
end GapsetGrowth
