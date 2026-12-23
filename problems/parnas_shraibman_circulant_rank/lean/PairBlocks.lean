module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Matrix

namespace ParnasRank

def baseSign {h : ℕ} (i j : Fin h) : Bool := decide (i ≤ j)

def flipSign {h : ℕ} (i j : Fin h) : Bool :=
  if (i.val = h-3 ∧ j.val = h-1) ∨ (i.val = h-1 ∧ j.val = h-3) then
    !(baseSign i j) else baseSign i j

def chosen {h : ℕ} (S : Fin h → Fin h → Bool) (x : Fin h × Bool) (j : Fin h) : Bool :=
  if S x.1 j then x.2 else !x.2

def blockMat {F : Type*} [Zero F] [One F] {h : ℕ}
    (S : Fin h → Fin h → Bool) : Matrix (Fin h × Bool) (Fin h × Bool) F :=
  fun x y => if y.2 = chosen S x y.1 then 1 else 0

end ParnasRank
