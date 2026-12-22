module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open scoped BigOperators
namespace PrimeLift
def res {p m r : Nat} (A : Fin m → Fin r → ℤ) (i : Fin m) : Fin r → ZMod p :=
  fun j => (A i j : ZMod p)
def Bad {p m r : Nat} (A : Fin m → Fin r → ℤ) : Prop :=
  (∀ i, res (p:=p) A i ≠ 0) ∧ (∀ I : Finset (Fin m), (∑ i ∈ I, res (p:=p) A i) = 0 →
    ∀ j, ((p : ℤ)^2) ∣ ∑ i ∈ I, A i j)
end PrimeLift
