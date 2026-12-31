module
public import problems.alesker_zonoid_moments.lean.PlanarFullMixed
public import problems.alesker_zonoid_moments.lean.PlanarPerturb
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
@[expose] public section
open Finset Filter MvPolynomial
open scoped BigOperators Topology
namespace AleskerMoment
noncomputable section

theorem basisDet_planeDet {m:ℕ} (U:Fin m→Vec 2) {I:Finset (Fin m)} (h:I.card=2) :
    basisDet U I=planeDet (U (I.orderIsoOfFin h 0).val) (U (I.orderIsoOfFin h 1).val) := by
  rw [basisDet,dite_eq_left h]
  change Matrix.det (Matrix.of (fun i j:Fin 2=> U (I.orderIsoOfFin h j).val i))=_
  rw [Matrix.det_fin_two,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply]
  unfold planeDet
  ring

theorem directional_eval_eq {d:ℕ} (e:Vec d) (q:ℕ) (x:Vec d) :
    eval x (directionalPolynomial e q)=directionalWeight e q x := by
  simp [directionalPolynomial,directionalWeight,eval_linear_form]

theorem planar_all_fullmixed {m q:ℕ} (hm:m=2+2*q)
    (hLP:PublishedLPTileFormula) (hpoly:PublishedMomentPolynomiality) (hcont:PublishedMomentContinuity)
    {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (P:MvPolynomial (Fin m) ℝ) (hP:MomentPoly (fun i=>centeredSegment (U i)) (directionalWeight e q) P) :
    0≤P.coeff (squarefreeIndex univ) := by
  obtain ⟨V,hVproj,hVdet,hVlim⟩:=generic_planar_approx he U
  have hK:∀i,CenteredZonoid (centeredSegment (U i)):=fun i=>centeredSegment_zonoid (U i)
  have hKn:∀n i,CenteredZonoid (centeredSegment (V n i)):=fun n i=>centeredSegment_zonoid (V n i)
  have hApp:∀i,Tendsto (fun n=>Metric.hausdorffDist (centeredSegment (V n i)) (centeredSegment (U i))) atTop (𝓝 0):=
    fun i=>centeredSegment_hausdorff_tendsto (hVlim i)
  choose Pn hdeg hPn using fun n=>hpoly 2 m (fun i=>centeredSegment (V n i)) (directionalPolynomial e q) (hKn n)
  have hP0:MomentPoly (fun i=>centeredSegment (U i)) (fun x=>eval x (directionalPolynomial e q)) P:=by
    simp_rw [directional_eval_eq]
    exact hP
  have hP1:∀n,MomentPoly (fun i=>centeredSegment (V n i)) (directionalWeight e q) (Pn n):=by
    intro n
    simpa only [directional_eval_eq] using hPn n
  have hlim:=hcont 2 m (fun i=>centeredSegment (U i)) (fun n i=>centeredSegment (V n i))
    (directionalPolynomial e q) P Pn hK hKn hApp hP0 hPn (squarefreeIndex univ)
  have hpos:∀ n,0≤(Pn n).coeff (squarefreeIndex univ):=by
    intro n
    apply planar_generic_fullmixed hm hLP he (V n) (hVproj n) _ (Pn n) (hP1 n)
    intro I hI
    have h:I.card=2:=(mem_powersetCard.mp hI).2
    rw [basisDet_planeDet _ h]
    exact hVdet n _ _ (planar_pair_order I h).ne
  exact ge_of_tendsto' hlim hpos

theorem planar_direction_zero_fullmixed {m q:ℕ} (hq:0<q) (U:Fin m→Vec 2)
    (P:MvPolynomial (Fin m) ℝ) (hP:MomentPoly (fun i=>centeredSegment (U i)) (directionalWeight (0:Vec 2) q) P) :
    0≤P.coeff (squarefreeIndex univ) := by
  have H:P=0:=polynomial_ext_nonnegative (by
    intro lam hlam
    rw [hP lam hlam]
    have hn:2*q≠0:=by omega
    simp [directionalWeight,hn])
  simp [H]

#print axioms planar_all_fullmixed
#print axioms planar_direction_zero_fullmixed
end
end AleskerMoment
