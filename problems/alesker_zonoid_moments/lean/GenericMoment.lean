module
public import problems.alesker_zonoid_moments.lean.GenericGeometry
public import problems.alesker_zonoid_moments.lean.LPFullMixed
@[expose] public section
open scoped BigOperators
open Finset MvPolynomial

namespace AleskerMoment.GenericWitness
noncomputable section

theorem directional_eval_U (j : Fin 7) : dotV e1 (U j)=1 := by
  simp [dotV,e1,U,Fin.sum_univ_three]

theorem generic_fourth_coeff (hLP : PublishedLPTileFormula)
    (P : MvPolynomial (Fin 7) ℝ)
    (hP : MomentPoly (fun i=>centeredSegment (U i)) (directionalWeight e1 2) P) :
    P.coeff (squarefreeIndex univ) = -384 := by
  rw [lp_fullmixed_directional (d:=3) (m:=7) (q:=2) (by decide)
    U W eta e1 hLP U_lpBases_nonempty all_basis_nonzero U_generic_heights P hP]
  simp_rw [directional_eval_U,mul_one]
  rw [actual_signed_basis_sum]
  norm_num

end
#print axioms generic_fourth_coeff
end AleskerMoment.GenericWitness
