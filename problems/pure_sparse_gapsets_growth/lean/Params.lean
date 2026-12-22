module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Basic

@[expose] public section


namespace GapsetGrowth

/-- `H` records the magnitudes of the negative offsets from twice the multiplicity. -/
structure Param where
  L : Finset ℕ
  H : Finset ℕ
  C : Finset ℕ
  deriving DecidableEq

namespace Param

def u (p : Param) : ℤ :=
  if p.L.Nonempty then (↑(p.L.sup id : ℕ) : ℤ) else -1

def v (p : Param) : ℤ :=
  if p.H.Nonempty then -(↑(p.H.sup id : ℕ) : ℤ)
  else if h : p.C.Nonempty then (p.C.min' h : ℤ) else 0

def a (p : Param) : ℕ := p.L.card + p.H.card + p.C.card - 1

def weight (p : Param) : ℕ := p.a + (p.u - p.v).toNat

def Valid (p : Param) : Prop :=
  0 ∉ p.L ∧ 0 ∉ p.H ∧ p.C ⊆ p.L ∧
  (p.H.Nonempty ∨ p.C.Nonempty) ∧
  ∀ c ∈ p.C, ∀ i j : ℕ, 0 < i → 0 < j → i + j = c → i ∈ p.L ∨ j ∈ p.L

end Param

/-- A bounded enumeration of parameter triples. The structural proof verifies that
all admissible triples of weight `w` lie within this explicit bound. -/
noncomputable def params (w : ℕ) : Finset Param := by
  classical
  let B := (Finset.Icc 1 (2*w+2)).powerset
  exact ((B ×ˢ B ×ˢ B).map ⟨fun z => ⟨z.1,z.2.1,z.2.2⟩, by
    rintro ⟨l,h,c⟩ ⟨l',h',c'⟩ he
    cases he
    rfl⟩).filter (fun p => p.Valid ∧ p.weight = w)

noncomputable def singletonParams (w : ℕ) : Finset Param := by
  classical
  exact (params w).filter (fun p => p.H = ∅ ∧ p.C.card = 1)

noncomputable def otherParams (w : ℕ) : Finset Param := by
  classical
  exact (params w).filter (fun p => ¬ (p.H = ∅ ∧ p.C.card = 1))

end GapsetGrowth
