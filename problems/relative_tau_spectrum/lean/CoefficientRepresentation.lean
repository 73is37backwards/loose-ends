module

public import problems.relative_tau_spectrum.lean.Decision

set_option warningAsError true
@[expose] public section

open Polynomial
namespace TauDecision

theorem coeff_polyList (l : List ℤ) (i : ℕ) : (polyList l).coeff i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [polyList]
  | cons a r ih =>
    cases i with
    | zero => simp [polyList]
    | succ i => simp only [polyList,Polynomial.coeff_add,Polynomial.coeff_C_succ,Polynomial.coeff_X_mul,zero_add,List.getElem?_cons_succ,ih]

/-- The executable coefficient-list representation covers every integer polynomial. -/
theorem polyList_surjective : Function.Surjective polyList := by
  intro Q
  let l := (List.range (Q.natDegree+1)).map Q.coeff
  refine ⟨l,?_⟩
  ext i
  rw [coeff_polyList]
  by_cases hi : i < Q.natDegree+1
  · simp [l,List.getElem?_map,List.getElem?_range hi]
  · have hn : (List.range (Q.natDegree+1))[i]? = none := by
      apply List.getElem?_eq_none
      simpa using hi
    simp [l,List.getElem?_map,hn,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)]

end TauDecision
