module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def vol {F : Type*} [MeasureSpace F] (K : Set F) : ℝ :=
  volume.real K

def Body {n : ℕ} (K : Set (E n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def Perp {n : ℕ} (u : E n) : Submodule ℝ (E n) := (ℝ ∙ u)ᗮ

def slice {n : ℕ} (K : Set (E n)) (u : E n) (s : ℝ) : Set (Perp u) :=
  {y | (y : E n) + s • u ∈ K}

def area {n : ℕ} (K : Set (E n)) (u : E n) (s : ℝ) : ℝ :=
  vol (slice K u s)

def fiber {n : ℕ} (K : Set (E n)) (u : E n) (y : Perp u) : Set ℝ :=
  {s | (y : E n) + s • u ∈ K}

def projection {n : ℕ} (K : Set (E n)) (u : E n) : Set (Perp u) :=
  {y | (fiber K u y).Nonempty}

def projectionArea {n : ℕ} (K : Set (E n)) (u : E n) : ℝ :=
  vol (projection K u)

def tube {n : ℕ} (B : Set (E n)) (u : E n) (l : ℝ) : Set (E n) :=
  {x | ∃ b ∈ B, ∃ t ∈ Icc 0 l, x = b + t • u}

def RightCylinder {n : ℕ} (C : Set (E n)) : Prop :=
  ∃ (B : Set (E n)) (u : E n) (l s : ℝ), ‖u‖ = 1 ∧ 0 < l ∧
    IsCompact B ∧ Convex ℝ B ∧ (∀ b ∈ B, inner ℝ u b = s) ∧ C = tube B u l

def erode {n : ℕ} (K : Set (E n)) (v : E n) (l : ℝ) : Set (E n) :=
  {x | x ∈ K ∧ x + l • v ∈ K}

def segment {n : ℕ} (u : E n) (a b : ℝ) : Set (E n) :=
  (fun t : ℝ => t • u) '' Icc a b

def slab {n : ℕ} (u : E n) (a b : ℝ) : Set (E n) :=
  {x | inner ℝ u x ∈ Icc a b}

def homothety {n : ℕ} (K : Set (E n)) (c : E n) (r : ℝ) : Set (E n) :=
  (fun x => c + r • x) '' K

def affineImage {n : ℕ} (K : Set (E n)) (T : E n ≃ₗ[ℝ] E n) (c : E n) : Set (E n) :=
  (fun x => c + T x) '' K

def CenteredSecondMoment {n : ℕ} (K : Set (E n)) (a : ℝ) : Prop :=
  ∀ u : E n, ‖u‖ = 1 →
    (∫ x in K, inner ℝ u x ∂volume) = 0 ∧
    (∫ x in K, (inner ℝ u x) ^ 2 ∂volume) = a * vol K

end
end MelzakCylinder
