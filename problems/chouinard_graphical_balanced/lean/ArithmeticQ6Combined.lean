module
public import problems.chouinard_graphical_balanced.lean.ArithmeticFast
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace6
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zerosQ6Step0 : Finset Key := ([(2, 0), (3, 1), (4, 2)] : List Key).toFinset

def keysQ6R0 : List Key := [(2, 1), (2, 1), (2, 0), (3, 3), (2, 0), (2, 1), (3, 3), (2, 1), (3, 3), (3, 3), (4, 0), (2, 1), (2, 1), (3, 0), (2, 1), (3, 4), (3, 3), (4, 8), (2, 1), (3, 3), (3, 4), (4, 8), (3, 0), (4, 8), (4, 8)]

def zerosQ6Step1 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 3), (3, 4), (4, 0), (4, 2), (4, 8)] : List Key).toFinset

theorem keysQ6R0_checked : certKeys traceQ6R0 = keysQ6R0 := by decide

theorem traceQ6R0_cutoff_checked : certStepCheck 6 12 keysQ6R0 traceQ6R0.kill.toList zerosQ6Step0 = true := by decide

theorem traceQ6R0_advance_checked : advance traceQ6R0 zerosQ6Step0 = zerosQ6Step1 := by decide

theorem traceQ6R0_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step0, x h = false)
    (hr : rowValue 6 12 traceQ6R0 x = 0 ∨ rowValue 6 12 traceQ6R0 x = 12) :
    ∀ h ∈ zerosQ6Step1, x h = false := by
  have H := certStep_zero 6 12 traceQ6R0 keysQ6R0 keysQ6R0_checked zerosQ6Step0 x hz hr traceQ6R0_cutoff_checked
  rwa [traceQ6R0_advance_checked] at H

def keysQ6R1 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 6)]

def zerosQ6Step2 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 3), (4, 6), (4, 8)] : List Key).toFinset

theorem keysQ6R1_checked : certKeys traceQ6R1 = keysQ6R1 := by decide

theorem traceQ6R1_cutoff_checked : certStepCheck 6 12 keysQ6R1 traceQ6R1.kill.toList zerosQ6Step1 = true := by decide

theorem traceQ6R1_advance_checked : advance traceQ6R1 zerosQ6Step1 = zerosQ6Step2 := by decide

theorem traceQ6R1_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step1, x h = false)
    (hr : rowValue 6 12 traceQ6R1 x = 0 ∨ rowValue 6 12 traceQ6R1 x = 12) :
    ∀ h ∈ zerosQ6Step2, x h = false := by
  have H := certStep_zero 6 12 traceQ6R1 keysQ6R1 keysQ6R1_checked zerosQ6Step1 x hz hr traceQ6R1_cutoff_checked
  rwa [traceQ6R1_advance_checked] at H

def keysQ6R2 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 4), (4, 5), (3, 4), (4, 5), (4, 10)]

def zerosQ6Step3 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 3), (4, 5), (4, 6), (4, 8), (4, 10)] : List Key).toFinset

theorem keysQ6R2_checked : certKeys traceQ6R2 = keysQ6R2 := by decide

theorem traceQ6R2_cutoff_checked : certStepCheck 6 12 keysQ6R2 traceQ6R2.kill.toList zerosQ6Step2 = true := by decide

theorem traceQ6R2_advance_checked : advance traceQ6R2 zerosQ6Step2 = zerosQ6Step3 := by decide

theorem traceQ6R2_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step2, x h = false)
    (hr : rowValue 6 12 traceQ6R2 x = 0 ∨ rowValue 6 12 traceQ6R2 x = 12) :
    ∀ h ∈ zerosQ6Step3, x h = false := by
  have H := certStep_zero 6 12 traceQ6R2 keysQ6R2 keysQ6R2_checked zerosQ6Step2 x hz hr traceQ6R2_cutoff_checked
  rwa [traceQ6R2_advance_checked] at H

def keysQ6R3 : List Key := [(2, 1), (2, 1), (2, 0), (3, 3), (2, 0), (2, 1), (3, 3), (2, 0), (3, 2), (3, 2), (4, 7), (2, 0), (2, 0), (3, 2), (2, 1), (3, 3), (3, 2), (4, 7), (2, 1), (3, 2), (3, 3), (4, 7), (3, 3), (4, 7), (4, 7)]

def zerosQ6Step4 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 3), (4, 5), (4, 6), (4, 7), (4, 8), (4, 10)] : List Key).toFinset

theorem keysQ6R3_checked : certKeys traceQ6R3 = keysQ6R3 := by decide

theorem traceQ6R3_cutoff_checked : certStepCheck 6 12 keysQ6R3 traceQ6R3.kill.toList zerosQ6Step3 = true := by decide

theorem traceQ6R3_advance_checked : advance traceQ6R3 zerosQ6Step3 = zerosQ6Step4 := by decide

theorem traceQ6R3_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step3, x h = false)
    (hr : rowValue 6 12 traceQ6R3 x = 0 ∨ rowValue 6 12 traceQ6R3 x = 12) :
    ∀ h ∈ zerosQ6Step4, x h = false := by
  have H := certStep_zero 6 12 traceQ6R3 keysQ6R3 keysQ6R3_checked zerosQ6Step3 x hz hr traceQ6R3_cutoff_checked
  rwa [traceQ6R3_advance_checked] at H

def keysQ6R4 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 0), (3, 1), (3, 3), (4, 4), (2, 0), (2, 0), (3, 1), (2, 1), (3, 2), (3, 3), (4, 4), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 0)]

def zerosQ6Step5 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 10)] : List Key).toFinset

theorem keysQ6R4_checked : certKeys traceQ6R4 = keysQ6R4 := by decide

theorem traceQ6R4_cutoff_checked : certStepCheck 6 12 keysQ6R4 traceQ6R4.kill.toList zerosQ6Step4 = true := by decide

theorem traceQ6R4_advance_checked : advance traceQ6R4 zerosQ6Step4 = zerosQ6Step5 := by decide

theorem traceQ6R4_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step4, x h = false)
    (hr : rowValue 6 12 traceQ6R4 x = 0 ∨ rowValue 6 12 traceQ6R4 x = 12) :
    ∀ h ∈ zerosQ6Step5, x h = false := by
  have H := certStep_zero 6 12 traceQ6R4 keysQ6R4 keysQ6R4_checked zerosQ6Step4 x hz hr traceQ6R4_cutoff_checked
  rwa [traceQ6R4_advance_checked] at H

def keysQ6R5 : List Key := [(2, 0), (2, 0), (2, 0), (3, 1), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 3), (4, 4), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 3), (4, 4), (2, 1), (3, 2), (3, 4), (4, 5), (3, 0), (4, 1), (4, 8)]

def zerosQ6Step6 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 10)] : List Key).toFinset

theorem keysQ6R5_checked : certKeys traceQ6R5 = keysQ6R5 := by decide

theorem traceQ6R5_cutoff_checked : certStepCheck 6 12 keysQ6R5 traceQ6R5.kill.toList zerosQ6Step5 = true := by decide

theorem traceQ6R5_advance_checked : advance traceQ6R5 zerosQ6Step5 = zerosQ6Step6 := by decide

theorem traceQ6R5_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step5, x h = false)
    (hr : rowValue 6 12 traceQ6R5 x = 0 ∨ rowValue 6 12 traceQ6R5 x = 12) :
    ∀ h ∈ zerosQ6Step6, x h = false := by
  have H := certStep_zero 6 12 traceQ6R5 keysQ6R5 keysQ6R5_checked zerosQ6Step5 x hz hr traceQ6R5_cutoff_checked
  rwa [traceQ6R5_advance_checked] at H

def keysQ6R6 : List Key := [(2, 1), (2, 0), (2, 0), (3, 2), (2, 0), (2, 1), (3, 3), (2, 1), (3, 2), (3, 3), (4, 7), (2, 0), (2, 1), (3, 3), (2, 1), (3, 2), (3, 3), (4, 7), (2, 1), (3, 2), (3, 4), (4, 9), (3, 0), (4, 1), (4, 8)]

def zerosQ6Step7 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)] : List Key).toFinset

theorem keysQ6R6_checked : certKeys traceQ6R6 = keysQ6R6 := by decide

theorem traceQ6R6_cutoff_checked : certStepCheck 6 12 keysQ6R6 traceQ6R6.kill.toList zerosQ6Step6 = true := by decide

theorem traceQ6R6_advance_checked : advance traceQ6R6 zerosQ6Step6 = zerosQ6Step7 := by decide

theorem traceQ6R6_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ6Step6, x h = false)
    (hr : rowValue 6 12 traceQ6R6 x = 0 ∨ rowValue 6 12 traceQ6R6 x = 12) :
    ∀ h ∈ zerosQ6Step7, x h = false := by
  have H := certStep_zero 6 12 traceQ6R6 keysQ6R6 keysQ6R6_checked zerosQ6Step6 x hz hr traceQ6R6_cutoff_checked
  rwa [traceQ6R6_advance_checked] at H

theorem traceQ6_all_zero (x : Key → Bool)
    (hmatch : ∀ h ∈ zerosQ6Step0, x h = false)
    (hrow : ∀ i : Fin traceQ6.size, rowValue 6 12 traceQ6[i] x = 0 ∨ rowValue 6 12 traceQ6[i] x = 12) :
    ∀ r i, 2 ≤ r → r+2 ≤ 6 → i < (levelAt r).size → x (r,i) = false := by
  have z0 := hmatch
  have z1 := traceQ6R0_zero x z0 (hrow ⟨0, by decide⟩)
  have z2 := traceQ6R1_zero x z1 (hrow ⟨1, by decide⟩)
  have z3 := traceQ6R2_zero x z2 (hrow ⟨2, by decide⟩)
  have z4 := traceQ6R3_zero x z3 (hrow ⟨3, by decide⟩)
  have z5 := traceQ6R4_zero x z4 (hrow ⟨4, by decide⟩)
  have z6 := traceQ6R5_zero x z5 (hrow ⟨5, by decide⟩)
  have z7 := traceQ6R6_zero x z6 (hrow ⟨6, by decide⟩)
  intro r i hr hq hi
  apply z7
  have hrUpper : r ≤ 4 := by omega
  interval_cases r
  · change i < 2 at hi
    interval_cases i <;> decide
  · change i < 5 at hi
    interval_cases i <;> decide
  · change i < 11 at hi
    interval_cases i <;> decide

end Chouinard
