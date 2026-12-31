module
public import problems.alesker_zonoid_moments.lean.FacetCoeff
public import problems.alesker_zonoid_moments.lean.SmallWitness
public import problems.alesker_zonoid_moments.lean.OrthogonalGeneral
@[expose] public section

namespace AleskerMoment.General
open scoped BigOperators
open Finset MvPolynomial
noncomputable section

/-- Centered segments satisfy the actual nonempty compact convex symmetry
requirements used in the arbitrary-body result. -/
theorem segment_centeredConvex {d : ℕ} (u : Vec d) :
    CenteredConvex (centeredSegment u) := by
  refine ⟨(centeredSegment_zonoid u).1,(centeredSegment_zonoid u).2.1,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨t,ht,ht',rfl⟩:=hx
    obtain ⟨s,hs,hs',rfl⟩:=hy
    refine ⟨a*t+b*s,?_,?_,?_⟩
    · nlinarith [mul_nonneg ha (show 0≤t+1 by linarith),
        mul_nonneg hb (show 0≤s+1 by linarith)]
    · nlinarith [mul_nonneg ha (show 0≤1-t by linarith),
        mul_nonneg hb (show 0≤1-s by linarith)]
    · rw [add_smul,smul_smul,smul_smul]
  · intro x hx
    obtain ⟨t,ht,ht',rfl⟩:=hx
    exact ⟨-t,by linarith,by linarith,by simp⟩

theorem small_family_centered (i : Fin 6) : CenteredConvex (family smallK smallU i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [family] using smallK_centered
  · simpa [family] using segment_centeredConvex (smallU j)

/-- Actual squarefree radial coefficient of the concrete six-summand
quadratic moment polynomial. No floating-point geometric calculation
is part of this proof. -/
theorem small_radial_moment_coeff (hFV : PublishedFacetFirstVariation)
    (R : MvPolynomial (Fin 6) ℝ)
    (hR : MomentPoly (family smallK smallU) (radialWeight 1) R) :
    R.coeff (squarefreeIndex univ) = -64 := by
  rw [actual_facet_coefficient hFV smallU smallK smallU_generic smallK_centered R hR]
  unfold facetSignedSupport
  rw [Finset.mul_sum]
  calc
    _ = ∑ f : Fin 10, 32 * supportValue smallK (facetNormal smallU f) *
      realSign (dotV (facetNormal smallU f) (smallU (omitIdx f 0))) *
      realSign (dotV (facetNormal smallU f) (smallU (omitIdx f 1))) *
      dotV (smallU (omitIdx f 0)) (smallU (omitIdx f 1)) := by
        apply Finset.sum_congr rfl
        intro f hf
        ring
    _ = -64 := small_radial_exact

/-- A concrete counterexample in dimension four. Polynomial existence
is the classical published polynomiality theorem for compact convex sets. -/
theorem quadratic_counterexample_four
    (hPoly : PublishedGeneralMomentPolynomiality) (hFV : PublishedFacetFirstVariation) :
    GeneralMomentNegative 4 1 := by
  obtain ⟨R,_,hR⟩ := hPoly 4 6 (family smallK smallU) (radialPolynomial 4 1)
    (fun i=>⟨(small_family_centered i).1,(small_family_centered i).2.1,
      (small_family_centered i).2.2.1⟩)
  have hw : (fun x : Vec 4 => eval x (radialPolynomial 4 1)) = radialWeight 1 := by
    funext x
    simp [radialPolynomial,radialWeight]
  rw [hw] at hR
  refine ⟨6,family smallK smallU,R,squarefreeIndex univ,small_family_centered,hR,?_⟩
  rw [small_radial_moment_coeff hFV R hR]
  norm_num

/-- For every dimension at least four, universal coefficientwise
quadratic-moment positivity fails for arbitrary origin-symmetric
compact convex summands. The d=3 question is not addressed here. -/
theorem quadratic_counterexample_ge_four
    (hPoly : PublishedGeneralMomentPolynomiality) (hFV : PublishedFacetFirstVariation)
    {d : ℕ} (hd : 4 ≤ d) : GeneralMomentNegative d 1 :=
  general_negative_of_le hPoly hd (quadratic_counterexample_four hPoly hFV)

end
#print axioms small_radial_moment_coeff
#print axioms quadratic_counterexample_four
#print axioms quadratic_counterexample_ge_four
end AleskerMoment.General
