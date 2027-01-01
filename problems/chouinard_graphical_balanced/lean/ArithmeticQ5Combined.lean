module
public import problems.chouinard_graphical_balanced.lean.ArithmeticFast
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace5
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zerosQ5Step0 : Finset Key := ([(2, 0), (3, 1)] : List Key).toFinset

def keysQ5R0 : List Key := [(2, 1), (2, 1), (2, 0), (3, 3), (2, 0), (2, 1), (3, 3), (2, 1), (3, 3), (3, 3)]

def zerosQ5Step1 : Finset Key := ([(2, 0), (2, 1), (3, 1), (3, 3)] : List Key).toFinset

theorem keysQ5R0_checked : certKeys traceQ5R0 = keysQ5R0 := by decide

theorem traceQ5R0_cutoff_checked : certStepCheck 5 6 keysQ5R0 traceQ5R0.kill.toList zerosQ5Step0 = true := by decide

theorem traceQ5R0_advance_checked : advance traceQ5R0 zerosQ5Step0 = zerosQ5Step1 := by decide

theorem traceQ5R0_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ5Step0, x h = false)
    (hr : rowValue 5 6 traceQ5R0 x = 0 ∨ rowValue 5 6 traceQ5R0 x = 6) :
    ∀ h ∈ zerosQ5Step1, x h = false := by
  have H := certStep_zero 5 6 traceQ5R0 keysQ5R0 keysQ5R0_checked zerosQ5Step0 x hz hr traceQ5R0_cutoff_checked
  rwa [traceQ5R0_advance_checked] at H

def keysQ5R1 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 0)]

def zerosQ5Step2 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3)] : List Key).toFinset

theorem keysQ5R1_checked : certKeys traceQ5R1 = keysQ5R1 := by decide

theorem traceQ5R1_cutoff_checked : certStepCheck 5 6 keysQ5R1 traceQ5R1.kill.toList zerosQ5Step1 = true := by decide

theorem traceQ5R1_advance_checked : advance traceQ5R1 zerosQ5Step1 = zerosQ5Step2 := by decide

theorem traceQ5R1_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ5Step1, x h = false)
    (hr : rowValue 5 6 traceQ5R1 x = 0 ∨ rowValue 5 6 traceQ5R1 x = 6) :
    ∀ h ∈ zerosQ5Step2, x h = false := by
  have H := certStep_zero 5 6 traceQ5R1 keysQ5R1 keysQ5R1_checked zerosQ5Step1 x hz hr traceQ5R1_cutoff_checked
  rwa [traceQ5R1_advance_checked] at H

def keysQ5R2 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4)]

def zerosQ5Step3 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4)] : List Key).toFinset

theorem keysQ5R2_checked : certKeys traceQ5R2 = keysQ5R2 := by decide

theorem traceQ5R2_cutoff_checked : certStepCheck 5 6 keysQ5R2 traceQ5R2.kill.toList zerosQ5Step2 = true := by decide

theorem traceQ5R2_advance_checked : advance traceQ5R2 zerosQ5Step2 = zerosQ5Step3 := by decide

theorem traceQ5R2_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ5Step2, x h = false)
    (hr : rowValue 5 6 traceQ5R2 x = 0 ∨ rowValue 5 6 traceQ5R2 x = 6) :
    ∀ h ∈ zerosQ5Step3, x h = false := by
  have H := certStep_zero 5 6 traceQ5R2 keysQ5R2 keysQ5R2_checked zerosQ5Step2 x hz hr traceQ5R2_cutoff_checked
  rwa [traceQ5R2_advance_checked] at H

theorem traceQ5_all_zero (x : Key → Bool)
    (hmatch : ∀ h ∈ zerosQ5Step0, x h = false)
    (hrow : ∀ i : Fin traceQ5.size, rowValue 5 6 traceQ5[i] x = 0 ∨ rowValue 5 6 traceQ5[i] x = 6) :
    ∀ r i, 2 ≤ r → r+2 ≤ 5 → i < (levelAt r).size → x (r,i) = false := by
  have z0 := hmatch
  have z1 := traceQ5R0_zero x z0 (hrow ⟨0, by decide⟩)
  have z2 := traceQ5R1_zero x z1 (hrow ⟨1, by decide⟩)
  have z3 := traceQ5R2_zero x z2 (hrow ⟨2, by decide⟩)
  intro r i hr hq hi
  apply z3
  have hrUpper : r ≤ 3 := by omega
  interval_cases r
  · change i < 2 at hi
    interval_cases i <;> decide
  · change i < 5 at hi
    interval_cases i <;> decide

end Chouinard
