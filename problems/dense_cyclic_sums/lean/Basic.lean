module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

/-- Occurrence vertices in C can have the same group label. The active
parts are finite sets of occurrence indices, second summands, and outputs. -/
structure DenseInstance (G C : Type*) where
  label : C → G
  X : Finset C
  Y : Finset G
  Z : Finset G

/-- A potential edge records one occurrence, a second summand, and an output. -/
abbrev Edge (G C : Type*) := C × G × G

variable {G C : Type*} [DecidableEq G] [DecidableEq C]

def DenseInstance.support (I : DenseInstance G C) : Finset G :=
  I.X.image I.label

def DenseInstance.multiplicity (I : DenseInstance G C) (a : G) : ℕ :=
  (I.X.filter (fun x => I.label x = a)).card

variable [Add G]

def DenseInstance.edges (I : DenseInstance G C) : Finset (Edge G C) :=
  (I.X ×ˢ (I.Y ×ˢ I.Z)).filter (fun e => I.label e.1 + e.2.1 = e.2.2)

omit [DecidableEq C] in
@[simp] theorem DenseInstance.mem_edges (I : DenseInstance G C) (e : Edge G C) :
    e ∈ I.edges ↔ e.1 ∈ I.X ∧ e.2.1 ∈ I.Y ∧ e.2.2 ∈ I.Z ∧
      I.label e.1 + e.2.1 = e.2.2 := by
  simp [DenseInstance.edges, and_assoc]

/-- A matching has no shared occurrence, second summand, or output. -/
structure IsMatching (M : Finset (Edge G C)) : Prop where
  injX : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b
  injY : ∀ a ∈ M, ∀ b ∈ M, a.2.1 = b.2.1 → a = b
  injZ : ∀ a ∈ M, ∀ b ∈ M, a.2.2 = b.2.2 → a = b

def degreeX (H : Finset (Edge G C)) (w : Edge G C → ℝ) (x : C) : ℝ :=
  ∑ e ∈ H.filter (fun e => e.1 = x), w e

def degreeY (H : Finset (Edge G C)) (w : Edge G C → ℝ) (y : G) : ℝ :=
  ∑ e ∈ H.filter (fun e => e.2.1 = y), w e

def degreeZ (H : Finset (Edge G C)) (w : Edge G C → ℝ) (z : G) : ℝ :=
  ∑ e ∈ H.filter (fun e => e.2.2 = z), w e

def totalWeight (H : Finset (Edge G C)) (w : Edge G C → ℝ) : ℝ :=
  ∑ e ∈ H, w e

structure IsFractionalMatching (H : Finset (Edge G C)) (w : Edge G C → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  zero_off : ∀ e ∉ H, w e = 0
  capX : ∀ x, degreeX H w x ≤ 1
  capY : ∀ y, degreeY H w y ≤ 1
  capZ : ∀ z, degreeZ H w z ≤ 1

structure IsVertexCover (H : Finset (Edge G C))
    (a : C → ℝ) (b c : G → ℝ) : Prop where
  nonnegX : ∀ x, 0 ≤ a x
  nonnegY : ∀ y, 0 ≤ b y
  nonnegZ : ∀ z, 0 ≤ c z
  edge : ∀ e ∈ H, 1 ≤ a e.1 + b e.2.1 + c e.2.2

def DenseInstance.coverWeight (I : DenseInstance G C)
    (a : C → ℝ) (b c : G → ℝ) : ℝ :=
  (∑ x ∈ I.X, a x) + (∑ y ∈ I.Y, b y) + ∑ z ∈ I.Z, c z

end DenseCyclicSums
