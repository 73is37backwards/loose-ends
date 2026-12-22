module

public import problems.pure_sparse_gapsets_growth.lean.DominantSeries
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open PowerSeries Finset
open scoped PowerSeries
namespace GapsetGrowth

theorem coeff_sum_monomials {ι : Type*} (s : Finset ι) (w : ι→ℕ) (n : ℕ) :
    coeff n (∑ i∈s,(X:ℝ⟦X⟧)^(w i)) = ((s.filter (fun i=>w i=n)).card:ℝ) := by
  rw [map_sum]
  simp only [PowerSeries.coeff_X_pow,eq_comm (a:=n)]
  rw [←sum_filter]
  simp

/-- Two possible pair singletons have degree one; taking both has degree two. -/
theorem low_states_polynomial (r:ℕ) :
    (∑ lo : Fin r → Fin 3,(X:ℝ⟦X⟧)^(∑ i,if lo i=2 then 2 else 1)) = (2*X+X^2)^r := by
  classical
  simp_rw [←prod_pow_eq_pow_sum]
  rw [show (∑ lo : Fin r → Fin 3, ∏ i,(X:ℝ⟦X⟧)^(if lo i=2 then 2 else 1)) =
      ∏ i : Fin r,∑ j : Fin 3,(X:ℝ⟦X⟧)^(if j=2 then 2 else 1) from by
        simpa only [Fintype.piFinset_univ] using
          (Finset.sum_prod_piFinset (univ : Finset (Fin 3)) (fun (_ : Fin r) j =>
            (X:ℝ⟦X⟧)^(if j=2 then 2 else 1)))]
  have he : (∑ j : Fin 3,(X:ℝ⟦X⟧)^(if j=2 then 2 else 1))=2*X+X^2 := by
    rw [Fin.sum_univ_three]
    norm_num
    ring
  simp only [he,prod_const,card_univ,Fintype.card_fin]

/-- Upper positions contribute one unit of width plus one if included.
State 2 is forbidden and the final position, if present, must be included. -/
noncomputable def upperLocal (d : ℕ) (i : Fin d) (s : Fin 3) : ℝ⟦X⟧ :=
  if s=2 ∨ (i.val+1=d ∧ s≠1) then 0 else X^(if s=1 then 2 else 1)

theorem upperLocal_sum (d : ℕ) (i : Fin d) :
    (∑ s : Fin 3, upperLocal d i s) =
      if i.val+1=d then X^2 else X+X^2 := by
  rw [Fin.sum_univ_three]
  by_cases h : i.val+1=d <;> simp [upperLocal,h]

theorem upper_states_poly_empty :
    (∑ up : Fin 0→Fin 3, ∏ i, upperLocal 0 i (up i)) = 1 := by simp

theorem upper_states_poly_succ (d:ℕ) :
    (∑ up : Fin (d+1)→Fin 3, ∏ i, upperLocal (d+1) i (up i)) = X^2*(X+X^2)^d := by
  classical
  rw [show (∑ up : Fin (d+1)→Fin 3, ∏ i, upperLocal (d+1) i (up i)) =
      ∏ i : Fin (d+1),∑ s : Fin 3,upperLocal (d+1) i s from by
        simpa only [Fintype.piFinset_univ] using
          (Finset.sum_prod_piFinset (univ : Finset (Fin 3)) (upperLocal (d+1)))]
  simp_rw [upperLocal_sum]
  rw [Fin.prod_univ_castSucc]
  have hlast : (Fin.last d).val+1=d+1 := rfl
  simp only [hlast,ite_true]
  have hc : ∀ i:Fin d, (Fin.castSucc i).val+1≠d+1 := by
    intro i
    have := i.isLt
    simp only [Fin.val_castSucc]
    omega
  simp only [hc,ite_false,prod_const,card_univ,Fintype.card_fin]
  ring

#print axioms coeff_sum_monomials
#print axioms low_states_polynomial
#print axioms upper_states_poly_succ
end GapsetGrowth
