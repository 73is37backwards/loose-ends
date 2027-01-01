module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
namespace KleeSimilarity
open Matrix
open scoped Matrix

/-- The closed intersection of finitely many affine halfspaces, in Euclidean
coordinates. -/
def polytope {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι → ℝ) : Set (κ → ℝ) :=
  {x | ∀ i, (A *ᵥ x) i ≤ b i}

/-- Coordinate boundedness, equivalent in finite dimension to Euclidean
boundedness. -/
def CoordBounded {κ : Type*} (S : Set (κ → ℝ)) : Prop :=
  ∃ R : ℝ, ∀ x ∈ S, ∀ j, |x j| ≤ R

/-- A point satisfying all inequalities strictly. -/
def StrictPoint {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι → ℝ) : Prop :=
  ∃ x : κ → ℝ, ∀ i, (A *ᵥ x) i < b i

/-- The Euclidean similarity onto an affine plane and exact equality of the
section with the image, expressed by its pullback. The Gram equation means
that columns are orthonormal, regardless of the choice of notation for vectors. -/
def SimilarSection {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    (S : Set (κ → ℝ)) (P : Set (τ → ℝ)) : Prop :=
  ∃ (Q : Matrix τ κ ℝ) (δ : ℝ) (y : τ → ℝ),
    Qᵀ * Q = 1 ∧ 0 < δ ∧ ∀ x, x ∈ S ↔ y + δ • (Q *ᵥ x) ∈ P

/-- The unit cube in an arbitrary finite coordinate index type. -/
def cube (τ : Type*) : Set (τ → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

end KleeSimilarity
