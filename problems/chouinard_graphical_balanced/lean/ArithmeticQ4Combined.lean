module
public import problems.chouinard_graphical_balanced.lean.ArithmeticFast
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace4
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zerosQ4Step0 : Finset Key := ([(2, 0)] : List Key).toFinset

def keysQ4R0 : List Key := [(2, 1), (2, 1), (2, 1)]

def zerosQ4Step1 : Finset Key := ([(2, 0), (2, 1)] : List Key).toFinset

theorem keysQ4R0_checked : certKeys traceQ4R0 = keysQ4R0 := by decide

theorem traceQ4R0_cutoff_checked : certStepCheck 4 2 keysQ4R0 traceQ4R0.kill.toList zerosQ4Step0 = true := by decide

theorem traceQ4R0_advance_checked : advance traceQ4R0 zerosQ4Step0 = zerosQ4Step1 := by decide

theorem traceQ4R0_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ4Step0, x h = false)
    (hr : rowValue 4 2 traceQ4R0 x = 0 ∨ rowValue 4 2 traceQ4R0 x = 2) :
    ∀ h ∈ zerosQ4Step1, x h = false := by
  have H := certStep_zero 4 2 traceQ4R0 keysQ4R0 keysQ4R0_checked zerosQ4Step0 x hz hr traceQ4R0_cutoff_checked
  rwa [traceQ4R0_advance_checked] at H

theorem traceQ4_all_zero (x : Key → Bool)
    (hmatch : ∀ h ∈ zerosQ4Step0, x h = false)
    (hrow : ∀ i : Fin traceQ4.size, rowValue 4 2 traceQ4[i] x = 0 ∨ rowValue 4 2 traceQ4[i] x = 2) :
    ∀ r i, 2 ≤ r → r+2 ≤ 4 → i < (levelAt r).size → x (r,i) = false := by
  have z0 := hmatch
  have z1 := traceQ4R0_zero x z0 (hrow ⟨0, by decide⟩)
  intro r i hr hq hi
  apply z1
  have hrUpper : r ≤ 2 := by omega
  interval_cases r
  · change i < 2 at hi
    interval_cases i <;> decide

end Chouinard
