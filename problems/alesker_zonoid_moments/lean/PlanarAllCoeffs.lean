module
public import problems.alesker_zonoid_moments.lean.PlanarAllMixed
public import problems.alesker_zonoid_moments.lean.Clone
public import problems.alesker_zonoid_moments.lean.CloneGeometry
public import problems.alesker_zonoid_moments.lean.Homogeneity
@[expose] public section
open Finset MvPolynomial Finsupp
open scoped BigOperators
namespace AleskerMoment
noncomputable section

/-- All coefficients of every directional even moment of planar centered
segments are nonnegative. Reduce a nonzero coefficient to its squarefree
polarization by replacing each segment with the precisely repeated family
of clones; common dilation shows all other degrees have zero coefficient. -/
theorem planar_segment_directional_positive {m q:ℕ}
    (hLP:PublishedLPTileFormula) (hpoly:PublishedMomentPolynomiality)
    (hcont:PublishedMomentContinuity) (e:Vec 2) (U:Fin m→Vec 2)
    (P:MvPolynomial (Fin m) ℝ)
    (hP:MomentPoly (fun i=>centeredSegment (U i)) (directionalWeight e q) P) :
    CoeffPositive P := by
  classical
  intro α
  by_cases hα : α.sum (fun _ k=>k) = 2+2*q
  · let f := cloneFinMap α (2+2*q) hα
    let Q := cloneHom f P
    have hQ : MomentPoly (fun j=>centeredSegment (U (f j))) (directionalWeight e q) Q := by
      intro lam hlam
      unfold Q
      rw [eval_cloneHom]
      change eval (groupedWeights f lam) P = _
      rw [hP (groupedWeights f lam) (groupedWeights_nonneg f lam hlam),
        weightedSum_clone U f lam hlam]
    apply coeff_nonneg_of_cloneFin α (2+2*q) hα P
    change 0≤Q.coeff (squarefreeIndex univ)
    by_cases he : e=0
    · by_cases hq : q=0
      · let e' : Vec 2 := fun _=>1
        have he' : e'≠0 := by
          intro hh
          have hh' := congrFun hh (0:Fin 2)
          norm_num [e'] at hh'
        have hQ' : MomentPoly (fun j=>centeredSegment (U (f j))) (directionalWeight e' q) Q := by
          intro lam hlam
          rw [hQ lam hlam]
          simp [directionalWeight,hq]
        exact planar_all_fullmixed rfl hLP hpoly hcont he' (fun j=>U (f j)) Q hQ'
      · exact planar_direction_zero_fullmixed (Nat.pos_of_ne_zero hq) (fun j=>U (f j)) Q (by simpa [he] using hQ)
    · exact planar_all_fullmixed rfl hLP hpoly hcont he (fun j=>U (f j)) Q hQ
  · rw [directionalMoment_coeff_zero (fun i=>centeredSegment (U i)) e P hP α hα]

end
#print axioms planar_segment_directional_positive
end AleskerMoment
