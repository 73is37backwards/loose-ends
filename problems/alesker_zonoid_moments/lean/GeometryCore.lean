module
public import problems.alesker_zonoid_moments.lean.PlanarAlgebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
open scoped BigOperators Topology
open Finset Filter MeasureTheory MvPolynomial

namespace AleskerMoment

noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Literal centered segment, including the zero segment. -/
def centeredSegment {d : ℕ} (v : Vec d) : Set (Vec d) :=
  {x | ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ x = t • v}

/-- Literal finite Minkowski linear combination. -/
def weightedSum {d m : ℕ} (K : Fin m → Set (Vec d)) (lam : Fin m → ℝ) :
    Set (Vec d) :=
  {x | ∃ z : Fin m → Vec d, (∀ i, z i ∈ K i) ∧ x = ∑ i, lam i • z i}

def CenteredZonotope {d : ℕ} (K : Set (Vec d)) : Prop :=
  ∃ (m : ℕ) (u : Fin m → Vec d),
    K = weightedSum (fun i=>centeredSegment (u i)) (fun _=>1)

/-- Hausdorff limit of centered zonotopes, with the nonempty compact
restriction explicit (the real-valued Hausdorff distance on empty sets
has a default convention in Mathlib). -/
def CenteredZonoid {d : ℕ} (K : Set (Vec d)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ ∃ Z : ℕ → Set (Vec d),
    (∀ n, CenteredZonotope (Z n)) ∧
    Tendsto (fun n=>Metric.hausdorffDist (Z n) K) atTop (𝓝 0)

def directionalWeight {d : ℕ} (e : Vec d) (q : ℕ) (x : Vec d) : ℝ :=
  (∑ j,e j*x j)^(2*q)

def radialWeight {d : ℕ} (q : ℕ) (x : Vec d) : ℝ :=
  (∑ j,x j^2)^q

def directionalPolynomial {d : ℕ} (e : Vec d) (q : ℕ) : MvPolynomial (Fin d) ℝ :=
  (linearForm e)^(2*q)

def radialPolynomial (d q : ℕ) : MvPolynomial (Fin d) ℝ :=
  (∑ i, X i ^ 2)^q

/-- Actual Lebesgue integral equality for every nonnegative weight tuple,
not an abstract placeholder coefficient. -/
def MomentPoly {d m : ℕ} (K : Fin m → Set (Vec d))
    (weight : Vec d → ℝ) (P : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ lam, (∀ i, 0≤lam i) →
    MvPolynomial.eval lam P = ∫ x in weightedSum K lam, weight x

def UniversalPositive (d q : ℕ) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set (Vec d)) (P : MvPolynomial (Fin m) ℝ),
    (∀ i, CenteredZonoid (K i)) → MomentPoly K (radialWeight q) P → CoeffPositive P

theorem centeredSegment_eq_image {d : ℕ} (v : Vec d) :
    centeredSegment v = (fun t:ℝ=> t • v) '' Set.Icc (-1) 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,ht',rfl⟩
    exact ⟨t,⟨ht,ht'⟩,rfl⟩
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    exact ⟨t,ht,ht',rfl⟩

theorem centeredSegment_zonotope {d : ℕ} (v : Vec d) :
    CenteredZonotope (centeredSegment v) := by
  refine ⟨1,fun _=>v,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨fun _=>x,fun _=>hx,?_⟩
    simp
  · rintro ⟨z,hz,rfl⟩
    simpa [Fin.sum_univ_one] using hz 0

theorem centeredSegment_zonoid {d : ℕ} (v : Vec d) :
    CenteredZonoid (centeredSegment v) := by
  refine ⟨?_,?_,fun _=>centeredSegment v,fun _=>centeredSegment_zonotope v,?_⟩
  · exact ⟨0,0,by norm_num,by norm_num,by simp⟩
  · rw [centeredSegment_eq_image]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  · simpa only [Metric.hausdorffDist_self_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=> (0:ℝ)) atTop (𝓝 0))

/-- Alesker, Integrals of Smooth and Analytic Functions over Minkowski's
Sums of Convex Sets, MSRI Publications 34, Corollary 2,
https://library.slmath.org/books/Book34/files/aleskerint.pdf (degree bound). -/
def PublishedMomentPolynomiality : Prop :=
  ∀ (d m : ℕ) (K : Fin m → Set (Vec d)) (W : MvPolynomial (Fin d) ℝ),
    (∀ i, CenteredZonoid (K i)) →
    ∃ P : MvPolynomial (Fin m) ℝ,
      P.totalDegree≤d+W.totalDegree ∧ MomentPoly K (fun x=>eval x W) P

/-- Standard mixed-volume nonnegativity (q=0). -/
def PublishedMixedVolumePositivity : Prop := ∀ d, UniversalPositive d 0

/-- Mao–Liu, arXiv:2612.19832, Theorem 1.1 and Corollary 1.2. -/
def PublishedQuadraticPositivity : Prop := ∀ d, UniversalPositive d 1

/-- Alesker, Integrals of Smooth and Analytic Functions over Minkowski's
Sums of Convex Sets, Theorem 3, with finite-degree interpolation;
also follows from dominated convergence of weighted volume. -/
def PublishedMomentContinuity : Prop :=
  ∀ (d m : ℕ) (K : Fin m → Set (Vec d))
    (Kn : ℕ → Fin m → Set (Vec d)) (W : MvPolynomial (Fin d) ℝ)
    (P : MvPolynomial (Fin m) ℝ) (Pn : ℕ → MvPolynomial (Fin m) ℝ),
    (∀ i, CenteredZonoid (K i)) →
    (∀ n i, CenteredZonoid (Kn n i)) →
    (∀ i, Tendsto (fun n=>Metric.hausdorffDist (Kn n i) (K i)) atTop (𝓝 0)) →
    MomentPoly K (fun x=>eval x W) P →
    (∀ n, MomentPoly (Kn n) (fun x=>eval x W) (Pn n)) →
    (∀ c, Tendsto (fun n=>(Pn n).coeff c) atTop (𝓝 (P.coeff c)))

/-- The basis determinant in the increasing order of its column labels. -/
def basisDet {d m : ℕ} (U : Fin m → Vec d) (I : Finset (Fin m)) : ℝ :=
  if h : I.card=d then
    Matrix.det (fun i j : Fin d=>U ((I.orderIsoOfFin h j).val) i)
  else 0

def lpBases {d m : ℕ} (U : Fin m → Vec d) : Finset (Finset (Fin m)) :=
  (univ.powersetCard d).filter fun I=>basisDet U I≠0

def dotV {d : ℕ} (x y : Vec d) : ℝ := ∑ i,x i*y i

def dualResidual {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (j : Fin m) : ℝ :=
  w j-dotV (eta I) (U j)

def realSign (x : ℝ) : ℝ := if x<0 then -1 else if x=0 then 0 else 1

def genericLPHeights {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) : Prop :=
  ∀ I∈lpBases U, (∀ i∈I,dotV (eta I) (U i)=w i) ∧
    (∀ j∉I, dualResidual U w eta I j≠0)

def unitCube (d : ℕ) : Set (Vec d) := {z | ∀ i, -1≤z i ∧ z i≤1}

def tilePoint {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m))
    (lam : Fin m → ℝ) (z : Vec d) : Vec d :=
  (∑ j∈(univ\I), (realSign (dualResidual U w eta I j)*lam j) • U j) +
    if h : I.card=d then
      ∑ k : Fin d, (z k*lam ((I.orderIsoOfFin h k).val)) •
        U ((I.orderIsoOfFin h k).val)
    else 0

/-- Mao–Liu, Lemma 2.2 (centered form of the LP zonotope tiling),
applied with the affine change of variables on each full-dimensional
tile. Every full minor is assumed nonzero, exactly as in the lemma;
generic heights use the positive-residual endpoint convention.
No coefficient sign assertion is part of this premise. Zero scales
follow by continuity from the positive-scale formula. -/
def PublishedLPTileFormula : Prop :=
  ∀ (d m : ℕ) (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (W : MvPolynomial (Fin d) ℝ)
    (lam : Fin m → ℝ),
    (lpBases U).Nonempty → (∀ I∈(univ : Finset (Fin m)).powersetCard d, basisDet U I≠0) →
    genericLPHeights U w eta → (∀ i,0≤lam i) →
    (∫ x in weightedSum (fun i=>centeredSegment (U i)) lam, eval x W) =
      ∑ I∈lpBases U, |basisDet U I| * (∏ i∈I,lam i) *
        (∫ z in unitCube d, eval (tilePoint U w eta I lam z) W)

end
end AleskerMoment
