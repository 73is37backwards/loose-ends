module
public import problems.alesker_zonoid_moments.lean.PlanarSort
public import problems.alesker_zonoid_moments.lean.LPFullMixed
public import problems.alesker_zonoid_moments.lean.PermutationReduction
@[expose] public section
open Finset MvPolynomial
open scoped BigOperators
namespace AleskerMoment
noncomputable section

theorem proj_sorted_fullmixed {m q:ℕ} (hm:m=2+2*q)
    (hLP:PublishedLPTileFormula) {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U))
    (P:MvPolynomial (Fin m) ℝ) (hP:MomentPoly (fun i=>centeredSegment (U i)) (directionalWeight e q) P) :
    0≤P.coeff (squarefreeIndex univ) := by
  rw [lp_fullmixed_directional hm U (fun i=>dotV e (U i)*(projSlope e U i)^2) (projEta e (projSlope e U)) e
    hLP (proj_lp_nonempty (by omega) he U ht hs) (proj_full_minors he U ht hs)
    (proj_generic_lp he U ht hs) P hP]
  apply mul_nonneg (by positivity)
  have H : ∀{m r:ℕ},m=2*r→∀ (U:Fin m→Vec 2),
      (∀ i,dotV e (U i)≠0)→StrictMono (projSlope e U)→
        0≤∑ I∈lpBases U, |basisDet U I| *
          (∏ k∈univ\I,realSign (dualResidual U (fun i=>dotV e (U i)*(projSlope e U i)^2) (projEta e (projSlope e U)) I k)*
            dotV e (U k)) := by
    intro n r hn V hV hsort
    subst n
    exact proj_lp_sum_nonneg r he V hV hsort
  exact H (r:=q+1) (by omega) U ht hs

theorem planar_generic_fullmixed {m q:ℕ} (hm:m=2+2*q)
    (hLP:PublishedLPTileFormula) {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0)
    (hAll:∀ I∈(univ:Finset (Fin m)).powersetCard 2,basisDet U I≠0)
    (P:MvPolynomial (Fin m) ℝ) (hP:MomentPoly (fun i=>centeredSegment (U i)) (directionalWeight e q) P) :
    0≤P.coeff (squarefreeIndex univ) := by
  obtain ⟨σ,hσ⟩:=finite_strict_sort (projSlope e U) (proj_slope_injective he U ht hAll)
  have hP':MomentPoly (fun i=>centeredSegment (U (σ i))) (directionalWeight e q) (rename σ.symm P):=
    momentPoly_reindex σ (fun i=>centeredSegment (U i)) (directionalWeight e q) P hP
  have H:=proj_sorted_fullmixed hm hLP he (fun i=>U (σ i)) (fun i=>ht (σ i)) hσ (rename σ.symm P) hP'
  rwa [squarefree_rename_equiv σ.symm P] at H

#print axioms planar_generic_fullmixed
end
end AleskerMoment
