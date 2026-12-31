module
public import problems.alesker_zonoid_moments.lean.PlanarAllCoeffs
public import problems.alesker_zonoid_moments.lean.FiniteDirections
public import problems.alesker_zonoid_moments.lean.GroupClosure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
@[expose] public section
open Finset MvPolynomial MeasureTheory
open scoped BigOperators
namespace AleskerMoment
noncomputable section

theorem weightedSum_compact {d m:ℕ} (K:Fin m→Set (Vec d))
    (hK:∀i,IsCompact (K i)) (lam:Fin m→ℝ) : IsCompact (weightedSum K lam) := by
  have H:weightedSum K lam = (fun z:Fin m→Vec d=>∑ i,lam i • z i) '' (Set.pi Set.univ K) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,fun i _=>hz i,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,fun i=>hz i (Set.mem_univ _),rfl⟩
  rw [H]
  apply (isCompact_univ_pi hK).image
  apply continuous_finsetSum
  intro i hi
  exact (continuous_const : Continuous (fun _ : Fin m → Vec d => lam i)).smul (continuous_apply i)

theorem radial_eval_eq {d:ℕ}(q:ℕ)(x:Vec d) : eval x (radialPolynomial d q)=radialWeight q x := by
  simp [radialPolynomial,radialWeight]

theorem directional_integrableOn_compact {d:ℕ}(q:ℕ)(e:Vec d){K:Set (Vec d)}
    (hK:IsCompact K): IntegrableOn (directionalWeight e q) K := by
  have h:Continuous (directionalWeight e q):=by
    unfold directionalWeight
    exact (continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))).pow _
  exact h.continuousOn.integrableOn_compact hK

theorem planar_segment_radial_positive (q:ℕ) (hLP:PublishedLPTileFormula)
    (hpoly:PublishedMomentPolynomiality) (hcont:PublishedMomentContinuity) :
    SegmentPositive 2 (radialPolynomial 2 q) := by
  intro m U R hR
  obtain ⟨e,c,hc,_,he⟩:=planar_finite_directions q
  let K:=fun i=>centeredSegment (U i)
  have hK:∀i,CenteredZonoid (K i):=fun i=>centeredSegment_zonoid _
  choose P hdeg hP using fun j=>hpoly 2 m K (directionalPolynomial (e j) q) hK
  have hP':∀j,MomentPoly K (directionalWeight (e j) q) (P j):=by
    intro j
    simpa only [directional_eval_eq] using hP j
  apply coeff_positive_of_finite_directions P R hc (fun j=>planar_segment_directional_positive hLP hpoly hcont (e j) U (P j) (hP' j))
  intro lam hlam
  rw [hR lam hlam]
  have hEvalP : ∀ j, eval lam (P j) = ∫ x in weightedSum K lam,directionalWeight (e j) q x :=
    fun j=>hP' j lam hlam
  simp_rw [radial_eval_eq,hEvalP]
  let S:=weightedSum K lam
  have hS:IsCompact S:=weightedSum_compact K (fun i=>(hK i).2.1) lam
  change c * (∫ x in S,radialWeight q x) = ∑ j,∫ x in S,directionalWeight (e j) q x
  rw [←integral_finsetSum univ (fun j _=>directional_integrableOn_compact q (e j) hS)]
  simp_rw [he]
  rw [integral_const_mul]

theorem planar_universal_positive (hLP:PublishedLPTileFormula)
    (hpoly:PublishedMomentPolynomiality) (hcont:PublishedMomentContinuity) (q:ℕ) :
    UniversalPositive 2 q := by
  intro m K P hK hP
  apply zonoid_positive_of_segment_positive hpoly hcont
    (planar_segment_radial_positive q hLP hpoly hcont) m K P hK
  simpa only [radial_eval_eq] using hP

#print axioms planar_universal_positive
end
end AleskerMoment
