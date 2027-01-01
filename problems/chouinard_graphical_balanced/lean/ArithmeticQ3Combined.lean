module
public import problems.chouinard_graphical_balanced.lean.ArithmeticFast
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace3
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zerosQ3Step0 : Finset Key := ([] : List Key).toFinset

theorem traceQ3_all_zero (x : Key → Bool)
    (_hmatch : ∀ h ∈ zerosQ3Step0, x h = false)
    (_hrow : ∀ i : Fin traceQ3.size, rowValue 3 1 traceQ3[i] x = 0 ∨ rowValue 3 1 traceQ3[i] x = 1) :
    ∀ r i, 2 ≤ r → r+2 ≤ 3 → i < (levelAt r).size → x (r,i) = false := by
  intro r i hr hq hi
  omega

end Chouinard
