module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
namespace AleskerMoment.General
open scoped BigOperators
open MvPolynomial Finset MeasureTheory
noncomputable section

/-- Nonempty compact convex sets symmetric about the origin. -/
def CenteredConvex {d : ℕ} (K : Set (Vec d)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ x∈K, -x∈K

/-- Alesker, MSRI Publications 34, Corollary 2, applied to all
nonempty compact convex sets, independently of origin symmetry. -/
def PublishedGeneralMomentPolynomiality : Prop :=
  ∀ (d m : ℕ) (K : Fin m → Set (Vec d)) (W : MvPolynomial (Fin d) ℝ),
    (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i)) →
    ∃ P : MvPolynomial (Fin m) ℝ,
      P.totalDegree≤d+W.totalDegree ∧ MomentPoly K (fun x=>eval x W) P

def GeneralMomentNegative (d q : ℕ) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Set (Vec d)) (P : MvPolynomial (Fin m) ℝ)
    (ν : Fin m →₀ ℕ),
      (∀ i, CenteredConvex (K i)) ∧ MomentPoly K (radialWeight q) P ∧ P.coeff ν<0

end
end AleskerMoment.General
