module
public import problems.alesker_zonoid_moments.lean.GeneralGeometryCore
public import problems.alesker_zonoid_moments.lean.MixedTile
public import problems.alesker_zonoid_moments.lean.TileIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
@[expose] public section
namespace AleskerMoment.General
open scoped BigOperators
open MvPolynomial Finset MeasureTheory
noncomputable section

/-- All ten complementary pairs and triples among five labels, in pair
lexicographic order; no dependent choice of a finite basis. -/
def omitIdx (f : Fin 10) : Fin 2 → Fin 5 :=
  ![![0,1],![0,2],![0,3],![0,4],![1,2],![1,3],![1,4],![2,3],![2,4],![3,4]] f

def basis (f : Fin 10) : Fin 3 → Fin 5 :=
  ![![2,3,4],![1,3,4],![1,2,4],![1,2,3],![0,3,4],![0,2,4],![0,2,3],
    ![0,1,4],![0,1,3],![0,1,2]] f

theorem basis_injective (f : Fin 10) : Function.Injective (basis f) := by
  revert f
  decide

theorem omit_injective (f : Fin 10) : Function.Injective (omitIdx f) := by
  revert f
  decide

theorem basis_omit_disjoint (f : Fin 10) (i : Fin 3) (j : Fin 2) :
    basis f i ≠ omitIdx f j := by
  revert f i j
  decide

theorem all_complementary_pairs (i j : Fin 5) (h : i < j) :
    ∃ f : Fin 10, omitIdx f 0 = i ∧ omitIdx f 1 = j := by
  revert i j
  decide

def facetNormal (U : Fin 5 → Vec 4) (f : Fin 10) : Vec 4 :=
  fun i => (-1:ℝ)^i.val *
    Matrix.det (fun j k : Fin 3 => U (basis f k) (i.succAbove j))

/-- All complementary four-column minors are nonzero. -/
def GenericFourDim (U : Fin 5 → Vec 4) : Prop :=
  ∀ (f : Fin 10) (j : Fin 2), dotV (facetNormal U f) (U (omitIdx f j)) ≠ 0

def supportValue {d : ℕ} (K : Set (Vec d)) (n : Vec d) : ℝ :=
  sSup ((dotV n) '' K)

def family (K : Set (Vec 4)) (U : Fin 5 → Vec 4) : Fin 6 → Set (Vec 4) :=
  Fin.cons K (fun i=>centeredSegment (U i))

def facetPoint (U : Fin 5 → Vec 4) (f : Fin 10)
    (lam : Fin 5 → ℝ) (z : Vec 3) : Vec 4 :=
  (∑ j : Fin 2, (realSign (dotV (facetNormal U f) (U (omitIdx f j))) *
      lam (omitIdx f j)) • U (omitIdx f j)) +
  ∑ j : Fin 3, (z j * lam (basis f j)) • U (basis f j)

def facetVariation (U : Fin 5 → Vec 4) (K : Set (Vec 4)) (lam : Fin 5 → ℝ) : ℝ :=
  ∑ f : Fin 10, 2 * supportValue K (facetNormal U f) *
    (∏ j : Fin 3, lam (basis f j)) *
    (∫ z in unitCube 3, radialWeight 1 (facetPoint U f lam z))

/-- Standard weighted first variation, Fradelizi–Langharst–Madiman–
Zvavitch, arXiv:2402.10314v3 Proposition 4.1 (p. 29), eq. (52),
specialized to positive-scale generic segment zonotopes and a
nonempty compact origin-symmetric convex summand K. The facet
parameterization follows from Schneider (1993), Theorem 1.7.5(c),
p. 41 and Corollary 2.4.2 p. 95; the unnormalized cofactor normal
absorbs the affine Euclidean area Jacobian (Ambrosio–Fusco–Pallara
(2000), Theorem 2.71, pp. 87–88). Opposite facets contribute equally
because the radial weight and K are origin-symmetric. This premise
is an identity of actual right derivatives of Lebesgue integrals;
it assumes no assertion about moment coefficients. -/
def PublishedFacetFirstVariation : Prop :=
  ∀ (U : Fin 5 → Vec 4) (K : Set (Vec 4)) (lam : Fin 5 → ℝ),
    GenericFourDim U → CenteredConvex K → (∀ i, 0 < lam i) →
    HasDerivWithinAt
      (fun s : ℝ => ∫ x in weightedSum (family K U) (Fin.cons s lam), radialWeight 1 x)
      (facetVariation U K lam) (Set.Ici 0) 0

end
end AleskerMoment.General
