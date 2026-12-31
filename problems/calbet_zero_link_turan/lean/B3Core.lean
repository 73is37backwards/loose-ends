module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
@[expose] public section

namespace SignedDaisies

open Finset
open scoped BigOperators

/-- Fano labels 1,...,7 represented by Fin 7, with the three-element
binary bases as edges (equivalently, triples whose XOR is nonzero). -/
def basisTriple (a b c : Fin 7) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Nat.xor (Nat.xor (a.val+1) (b.val+1)) (c.val+1) ≠ 0

/-- A copy of the r-augmentation of the Fano complement: common roots
S of size r−3 and an injective placement of the seven petal labels, all
disjoint from the roots, with all binary basis triples accepted. -/
def B3Copy {n : ℕ} (r : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (S : Finset (Fin n)) (f : Fin 7 → Fin n),
    S.card + 3 = r ∧ Function.Injective f ∧ (∀ i, f i ∉ S) ∧
    ∀ a b c, basisTriple a b c → S ∪ {f a, f b, f c} ∈ E

/-- A rank-r maximal-minor coordinate system has the three-term
Grassmann–Plücker relation on any four ordered points outside r−2
fixed indices. Only this elementary relation is needed for obstruction. -/
def PluckerRankTwo {n : ℕ} (r : ℕ) (D : Finset (Fin n) → ZMod 3) : Prop :=
  ∀ (I : Finset (Fin n)) (a b c d : Fin n),
    I.card + 2 = r → a < b → b < c → c < d →
    a ∉ I → b ∉ I → c ∉ I → d ∉ I →
    D (I ∪ {a,b}) * D (I ∪ {c,d}) -
    D (I ∪ {a,c}) * D (I ∪ {b,d}) +
    D (I ∪ {a,d}) * D (I ∪ {b,c}) = 0

def SignedEdges {n : ℕ} (r : ℕ) (D : Finset (Fin n) → ZMod 3) (c : ZMod 3) :
    Finset (Finset (Fin n)) :=
  (univ.powersetCard r).filter (fun S=>D S=c)

end SignedDaisies
