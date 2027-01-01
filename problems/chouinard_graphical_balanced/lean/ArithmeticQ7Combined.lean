module
public import problems.chouinard_graphical_balanced.lean.ArithmeticFast
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7
public import Mathlib.Tactic
@[expose] public section

open Finset
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zerosQ7Step0 : Finset Key := ([(2, 0), (3, 1), (4, 2), (5, 5)] : List Key).toFinset

def keysQ7R0 : List Key := [(2, 1), (2, 1), (2, 1), (3, 0), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 0), (2, 1), (3, 3), (2, 1), (3, 3), (3, 4), (4, 8), (2, 1), (3, 2), (3, 3), (4, 7), (3, 3), (4, 7), (4, 9), (5, 2), (2, 0), (2, 1), (3, 3), (2, 1), (3, 3), (3, 4), (4, 8), (2, 1), (3, 2), (3, 3), (4, 7), (3, 3), (4, 7), (4, 9), (5, 2), (2, 1), (3, 2), (3, 4), (4, 9), (3, 4), (4, 9), (4, 10), (5, 22), (3, 0), (4, 1), (4, 8), (5, 2), (4, 8), (5, 2), (5, 22)]

def zerosQ7Step1 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (4, 2), (4, 7), (4, 8), (4, 9), (5, 2), (5, 5)] : List Key).toFinset

theorem keysQ7R0_checked : certKeys traceQ7R0 = keysQ7R0 := by decide

theorem traceQ7R0_cutoff_checked : certStepCheck 7 60 keysQ7R0 traceQ7R0.kill.toList zerosQ7Step0 = true := by decide

theorem traceQ7R0_advance_checked : advance traceQ7R0 zerosQ7Step0 = zerosQ7Step1 := by decide

theorem traceQ7R0_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step0, x h = false)
    (hr : rowValue 7 60 traceQ7R0 x = 0 ∨ rowValue 7 60 traceQ7R0 x = 60) :
    ∀ h ∈ zerosQ7Step1, x h = false := by
  have H := certStep_zero 7 60 traceQ7R0 keysQ7R0 keysQ7R0_checked zerosQ7Step0 x hz hr traceQ7R0_cutoff_checked
  rwa [traceQ7R0_advance_checked] at H

def keysQ7R1 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 4), (4, 5), (3, 4), (4, 5), (4, 10), (5, 13), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 4), (4, 5), (3, 4), (4, 5), (4, 10), (5, 13), (2, 1), (3, 2), (3, 4), (4, 5), (3, 4), (4, 5), (4, 10), (5, 13), (3, 4), (4, 5), (4, 10), (5, 13), (4, 10), (5, 13), (5, 25)]

def zerosQ7Step2 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 5), (4, 7), (4, 8), (4, 9), (4, 10), (5, 2), (5, 5), (5, 13), (5, 25)] : List Key).toFinset

theorem keysQ7R1_checked : certKeys traceQ7R1 = keysQ7R1 := by decide

theorem traceQ7R1_cutoff_checked : certStepCheck 7 60 keysQ7R1 traceQ7R1.kill.toList zerosQ7Step1 = true := by decide

theorem traceQ7R1_advance_checked : advance traceQ7R1 zerosQ7Step1 = zerosQ7Step2 := by decide

theorem traceQ7R1_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step1, x h = false)
    (hr : rowValue 7 60 traceQ7R1 x = 0 ∨ rowValue 7 60 traceQ7R1 x = 60) :
    ∀ h ∈ zerosQ7Step2, x h = false := by
  have H := certStep_zero 7 60 traceQ7R1 keysQ7R1 keysQ7R1_checked zerosQ7Step1 x hz hr traceQ7R1_cutoff_checked
  rwa [traceQ7R1_advance_checked] at H

def keysQ7R2 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 0), (3, 1), (3, 3), (4, 4), (2, 0), (2, 0), (3, 1), (2, 1), (3, 2), (3, 3), (4, 4), (2, 0), (3, 1), (3, 2), (4, 3), (3, 2), (4, 3), (4, 7), (5, 10), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 1), (3, 2), (3, 3), (4, 4), (3, 2), (4, 3), (4, 7), (5, 10), (2, 1), (3, 2), (3, 2), (4, 3), (3, 3), (4, 4), (4, 7), (5, 10), (3, 3), (4, 4), (4, 7), (5, 10), (4, 7), (5, 10), (5, 1)]

def zerosQ7Step3 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4), (4, 5), (4, 7), (4, 8), (4, 9), (4, 10), (5, 1), (5, 2), (5, 5), (5, 10), (5, 13), (5, 25)] : List Key).toFinset

theorem keysQ7R2_checked : certKeys traceQ7R2 = keysQ7R2 := by decide

theorem traceQ7R2_cutoff_checked : certStepCheck 7 60 keysQ7R2 traceQ7R2.kill.toList zerosQ7Step2 = true := by decide

theorem traceQ7R2_advance_checked : advance traceQ7R2 zerosQ7Step2 = zerosQ7Step3 := by decide

theorem traceQ7R2_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step2, x h = false)
    (hr : rowValue 7 60 traceQ7R2 x = 0 ∨ rowValue 7 60 traceQ7R2 x = 60) :
    ∀ h ∈ zerosQ7Step3, x h = false := by
  have H := certStep_zero 7 60 traceQ7R2 keysQ7R2 keysQ7R2_checked zerosQ7Step2 x hz hr traceQ7R2_cutoff_checked
  rwa [traceQ7R2_advance_checked] at H

def keysQ7R3 : List Key := [(2, 1), (2, 1), (2, 1), (3, 0), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 1), (3, 2), (3, 2), (4, 6), (3, 2), (4, 6), (4, 6), (5, 0), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 1), (3, 2), (3, 2), (4, 6), (3, 2), (4, 6), (4, 6), (5, 0), (2, 1), (3, 2), (3, 2), (4, 6), (3, 2), (4, 6), (4, 6), (5, 0), (3, 0), (4, 1), (4, 1), (5, 0), (4, 1), (5, 0), (5, 0)]

def zerosQ7Step4 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 5), (5, 10), (5, 13), (5, 25)] : List Key).toFinset

theorem keysQ7R3_checked : certKeys traceQ7R3 = keysQ7R3 := by decide

theorem traceQ7R3_cutoff_checked : certStepCheck 7 60 keysQ7R3 traceQ7R3.kill.toList zerosQ7Step3 = true := by decide

theorem traceQ7R3_advance_checked : advance traceQ7R3 zerosQ7Step3 = zerosQ7Step4 := by decide

theorem traceQ7R3_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step3, x h = false)
    (hr : rowValue 7 60 traceQ7R3 x = 0 ∨ rowValue 7 60 traceQ7R3 x = 60) :
    ∀ h ∈ zerosQ7Step4, x h = false := by
  have H := certStep_zero 7 60 traceQ7R3 keysQ7R3 keysQ7R3_checked zerosQ7Step3 x hz hr traceQ7R3_cutoff_checked
  rwa [traceQ7R3_advance_checked] at H

def keysQ7R4 : List Key := [(2, 1), (2, 1), (2, 1), (3, 0), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 0), (3, 1), (3, 1), (4, 3), (3, 1), (4, 3), (4, 3), (5, 4), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 1), (2, 1), (3, 2), (3, 2), (4, 6), (3, 2), (4, 6), (4, 6), (5, 0), (2, 1), (3, 2), (3, 2), (4, 6), (3, 2), (4, 6), (4, 6), (5, 0), (3, 3), (4, 4), (4, 4), (5, 15), (4, 4), (5, 15), (5, 15)]

def zerosQ7Step5 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 10), (5, 13), (5, 15), (5, 25)] : List Key).toFinset

theorem keysQ7R4_checked : certKeys traceQ7R4 = keysQ7R4 := by decide

theorem traceQ7R4_cutoff_checked : certStepCheck 7 60 keysQ7R4 traceQ7R4.kill.toList zerosQ7Step4 = true := by decide

theorem traceQ7R4_advance_checked : advance traceQ7R4 zerosQ7Step4 = zerosQ7Step5 := by decide

theorem traceQ7R4_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step4, x h = false)
    (hr : rowValue 7 60 traceQ7R4 x = 0 ∨ rowValue 7 60 traceQ7R4 x = 60) :
    ∀ h ∈ zerosQ7Step5, x h = false := by
  have H := certStep_zero 7 60 traceQ7R4 keysQ7R4 keysQ7R4_checked zerosQ7Step4 x hz hr traceQ7R4_cutoff_checked
  rwa [traceQ7R4_advance_checked] at H

def keysQ7R5 : List Key := [(2, 1), (2, 1), (2, 0), (3, 3), (2, 0), (2, 1), (3, 3), (2, 0), (3, 2), (3, 2), (4, 7), (2, 0), (2, 0), (3, 2), (2, 1), (3, 3), (3, 2), (4, 7), (2, 1), (3, 2), (3, 3), (4, 7), (3, 3), (4, 7), (4, 7), (5, 1), (2, 0), (2, 1), (3, 3), (2, 1), (3, 3), (3, 3), (4, 0), (2, 1), (3, 2), (3, 4), (4, 9), (3, 3), (4, 7), (4, 9), (5, 21), (2, 1), (3, 2), (3, 3), (4, 7), (3, 4), (4, 9), (4, 9), (5, 21), (3, 0), (4, 1), (4, 8), (5, 2), (4, 8), (5, 2), (5, 18)]

def zerosQ7Step6 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 10), (5, 13), (5, 15), (5, 18), (5, 25)] : List Key).toFinset

theorem keysQ7R5_checked : certKeys traceQ7R5 = keysQ7R5 := by decide

theorem traceQ7R5_cutoff_checked : certStepCheck 7 60 keysQ7R5 traceQ7R5.kill.toList zerosQ7Step5 = true := by decide

theorem traceQ7R5_advance_checked : advance traceQ7R5 zerosQ7Step5 = zerosQ7Step6 := by decide

theorem traceQ7R5_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step5, x h = false)
    (hr : rowValue 7 60 traceQ7R5 x = 0 ∨ rowValue 7 60 traceQ7R5 x = 60) :
    ∀ h ∈ zerosQ7Step6, x h = false := by
  have H := certStep_zero 7 60 traceQ7R5 keysQ7R5 keysQ7R5_checked zerosQ7Step5 x hz hr traceQ7R5_cutoff_checked
  rwa [traceQ7R5_advance_checked] at H

def keysQ7R6 : List Key := [(2, 0), (2, 0), (2, 0), (3, 1), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 1), (4, 2), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 1), (4, 2), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 3), (5, 6), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 1), (4, 2), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 3), (5, 6), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 3), (5, 6), (3, 4), (4, 5), (4, 5), (5, 8), (4, 5), (5, 8), (5, 8)]

def zerosQ7Step7 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 6), (5, 8), (5, 10), (5, 13), (5, 15), (5, 18), (5, 25)] : List Key).toFinset

theorem keysQ7R6_checked : certKeys traceQ7R6 = keysQ7R6 := by decide

theorem traceQ7R6_cutoff_checked : certStepCheck 7 60 keysQ7R6 traceQ7R6.kill.toList zerosQ7Step6 = true := by decide

theorem traceQ7R6_advance_checked : advance traceQ7R6 zerosQ7Step6 = zerosQ7Step7 := by decide

theorem traceQ7R6_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step6, x h = false)
    (hr : rowValue 7 60 traceQ7R6 x = 0 ∨ rowValue 7 60 traceQ7R6 x = 60) :
    ∀ h ∈ zerosQ7Step7, x h = false := by
  have H := certStep_zero 7 60 traceQ7R6 keysQ7R6 keysQ7R6_checked zerosQ7Step6 x hz hr traceQ7R6_cutoff_checked
  rwa [traceQ7R6_advance_checked] at H

def keysQ7R7 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 6), (5, 9), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 6), (5, 9), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 6), (5, 9), (3, 4), (4, 5), (4, 5), (5, 8), (4, 5), (5, 8), (5, 16)]

def zerosQ7Step8 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 13), (5, 15), (5, 16), (5, 18), (5, 25)] : List Key).toFinset

theorem keysQ7R7_checked : certKeys traceQ7R7 = keysQ7R7 := by decide

theorem traceQ7R7_cutoff_checked : certStepCheck 7 60 keysQ7R7 traceQ7R7.kill.toList zerosQ7Step7 = true := by decide

theorem traceQ7R7_advance_checked : advance traceQ7R7 zerosQ7Step7 = zerosQ7Step8 := by decide

theorem traceQ7R7_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step7, x h = false)
    (hr : rowValue 7 60 traceQ7R7 x = 0 ∨ rowValue 7 60 traceQ7R7 x = 60) :
    ∀ h ∈ zerosQ7Step8, x h = false := by
  have H := certStep_zero 7 60 traceQ7R7 keysQ7R7 keysQ7R7_checked zerosQ7Step7 x hz hr traceQ7R7_cutoff_checked
  rwa [traceQ7R7_advance_checked] at H

def keysQ7R8 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 1), (3, 2), (3, 2), (4, 3), (3, 2), (4, 3), (4, 6), (5, 9), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 9), (5, 12), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 9), (5, 12), (3, 4), (4, 5), (4, 9), (5, 12), (4, 9), (5, 12), (5, 23)]

def zerosQ7Step9 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 12), (5, 13), (5, 15), (5, 16), (5, 18), (5, 23), (5, 25)] : List Key).toFinset

theorem keysQ7R8_checked : certKeys traceQ7R8 = keysQ7R8 := by decide

theorem traceQ7R8_cutoff_checked : certStepCheck 7 60 keysQ7R8 traceQ7R8.kill.toList zerosQ7Step8 = true := by decide

theorem traceQ7R8_advance_checked : advance traceQ7R8 zerosQ7Step8 = zerosQ7Step9 := by decide

theorem traceQ7R8_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step8, x h = false)
    (hr : rowValue 7 60 traceQ7R8 x = 0 ∨ rowValue 7 60 traceQ7R8 x = 60) :
    ∀ h ∈ zerosQ7Step9, x h = false := by
  have H := certStep_zero 7 60 traceQ7R8 keysQ7R8 keysQ7R8_checked zerosQ7Step8 x hz hr traceQ7R8_cutoff_checked
  rwa [traceQ7R8_advance_checked] at H

def keysQ7R9 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (2, 0), (3, 2), (2, 0), (3, 2), (3, 2), (4, 6), (2, 0), (3, 2), (3, 2), (4, 6), (3, 2), (4, 6), (4, 5), (5, 16), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 4), (4, 5), (3, 4), (4, 5), (4, 10), (5, 13), (2, 1), (3, 3), (3, 3), (4, 7), (3, 3), (4, 7), (4, 9), (5, 20), (3, 3), (4, 7), (4, 9), (5, 20), (4, 9), (5, 20), (5, 24)]

def zerosQ7Step10 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 12), (5, 13), (5, 15), (5, 16), (5, 18), (5, 20), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R9_checked : certKeys traceQ7R9 = keysQ7R9 := by decide

theorem traceQ7R9_cutoff_checked : certStepCheck 7 60 keysQ7R9 traceQ7R9.kill.toList zerosQ7Step9 = true := by decide

theorem traceQ7R9_advance_checked : advance traceQ7R9 zerosQ7Step9 = zerosQ7Step10 := by decide

theorem traceQ7R9_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step9, x h = false)
    (hr : rowValue 7 60 traceQ7R9 x = 0 ∨ rowValue 7 60 traceQ7R9 x = 60) :
    ∀ h ∈ zerosQ7Step10, x h = false := by
  have H := certStep_zero 7 60 traceQ7R9 keysQ7R9 keysQ7R9_checked zerosQ7Step9 x hz hr traceQ7R9_cutoff_checked
  rwa [traceQ7R9_advance_checked] at H

def keysQ7R10 : List Key := [(2, 1), (2, 1), (2, 1), (3, 4), (2, 1), (2, 1), (3, 0), (2, 0), (3, 3), (3, 3), (4, 8), (2, 1), (2, 0), (3, 3), (2, 1), (3, 0), (3, 3), (4, 8), (2, 1), (3, 4), (3, 3), (4, 8), (3, 3), (4, 8), (4, 0), (5, 14), (2, 0), (2, 1), (3, 3), (2, 1), (3, 3), (3, 0), (4, 8), (2, 1), (3, 3), (3, 4), (4, 8), (3, 3), (4, 0), (4, 8), (5, 14), (2, 1), (3, 3), (3, 3), (4, 0), (3, 4), (4, 8), (4, 8), (5, 14), (3, 0), (4, 8), (4, 8), (5, 14), (4, 8), (5, 14), (5, 14)]

def zerosQ7Step11 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 18), (5, 20), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R10_checked : certKeys traceQ7R10 = keysQ7R10 := by decide

theorem traceQ7R10_cutoff_checked : certStepCheck 7 60 keysQ7R10 traceQ7R10.kill.toList zerosQ7Step10 = true := by decide

theorem traceQ7R10_advance_checked : advance traceQ7R10 zerosQ7Step10 = zerosQ7Step11 := by decide

theorem traceQ7R10_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step10, x h = false)
    (hr : rowValue 7 60 traceQ7R10 x = 0 ∨ rowValue 7 60 traceQ7R10 x = 60) :
    ∀ h ∈ zerosQ7Step11, x h = false := by
  have H := certStep_zero 7 60 traceQ7R10 keysQ7R10 keysQ7R10_checked zerosQ7Step10 x hz hr traceQ7R10_cutoff_checked
  rwa [traceQ7R10_advance_checked] at H

def keysQ7R11 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 1), (3, 2), (2, 0), (3, 1), (3, 3), (4, 4), (2, 0), (2, 0), (3, 1), (2, 1), (3, 2), (3, 3), (4, 4), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 0), (5, 3), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 0), (4, 1), (2, 1), (3, 2), (3, 4), (4, 5), (3, 3), (4, 4), (4, 8), (5, 11), (2, 1), (3, 2), (3, 3), (4, 4), (3, 4), (4, 5), (4, 8), (5, 11), (3, 0), (4, 1), (4, 8), (5, 11), (4, 8), (5, 11), (5, 14)]

def zerosQ7Step12 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 18), (5, 20), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R11_checked : certKeys traceQ7R11 = keysQ7R11 := by decide

theorem traceQ7R11_cutoff_checked : certStepCheck 7 60 keysQ7R11 traceQ7R11.kill.toList zerosQ7Step11 = true := by decide

theorem traceQ7R11_advance_checked : advance traceQ7R11 zerosQ7Step11 = zerosQ7Step12 := by decide

theorem traceQ7R11_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step11, x h = false)
    (hr : rowValue 7 60 traceQ7R11 x = 0 ∨ rowValue 7 60 traceQ7R11 x = 60) :
    ∀ h ∈ zerosQ7Step12, x h = false := by
  have H := certStep_zero 7 60 traceQ7R11 keysQ7R11 keysQ7R11_checked zerosQ7Step11 x hz hr traceQ7R11_cutoff_checked
  rwa [traceQ7R11_advance_checked] at H

def keysQ7R12 : List Key := [(2, 1), (2, 1), (2, 0), (3, 3), (2, 0), (2, 1), (3, 3), (2, 0), (3, 2), (3, 2), (4, 7), (2, 0), (2, 0), (3, 2), (2, 1), (3, 3), (3, 2), (4, 7), (2, 0), (3, 1), (3, 2), (4, 4), (3, 2), (4, 4), (4, 6), (5, 17), (2, 0), (2, 0), (3, 2), (2, 0), (3, 2), (3, 1), (4, 4), (2, 1), (3, 2), (3, 3), (4, 7), (3, 2), (4, 6), (4, 4), (5, 17), (2, 1), (3, 2), (3, 2), (4, 6), (3, 3), (4, 7), (4, 4), (5, 17), (3, 3), (4, 4), (4, 7), (5, 17), (4, 7), (5, 17), (5, 17)]

def zerosQ7Step13 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 20), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R12_checked : certKeys traceQ7R12 = keysQ7R12 := by decide

theorem traceQ7R12_cutoff_checked : certStepCheck 7 60 keysQ7R12 traceQ7R12.kill.toList zerosQ7Step12 = true := by decide

theorem traceQ7R12_advance_checked : advance traceQ7R12 zerosQ7Step12 = zerosQ7Step13 := by decide

theorem traceQ7R12_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step12, x h = false)
    (hr : rowValue 7 60 traceQ7R12 x = 0 ∨ rowValue 7 60 traceQ7R12 x = 60) :
    ∀ h ∈ zerosQ7Step13, x h = false := by
  have H := certStep_zero 7 60 traceQ7R12 keysQ7R12 keysQ7R12_checked zerosQ7Step12 x hz hr traceQ7R12_cutoff_checked
  rwa [traceQ7R12_advance_checked] at H

def keysQ7R13 : List Key := [(2, 1), (2, 0), (2, 0), (3, 2), (2, 0), (2, 0), (3, 2), (2, 1), (3, 2), (3, 2), (4, 6), (2, 0), (2, 1), (3, 3), (2, 1), (3, 2), (3, 3), (4, 7), (2, 0), (3, 1), (3, 2), (4, 4), (3, 3), (4, 4), (4, 7), (5, 17), (2, 0), (2, 1), (3, 3), (2, 0), (3, 1), (3, 2), (4, 4), (2, 1), (3, 2), (3, 3), (4, 7), (3, 3), (4, 4), (4, 7), (5, 17), (2, 1), (3, 2), (3, 4), (4, 9), (3, 3), (4, 4), (4, 9), (5, 19), (3, 3), (4, 4), (4, 9), (5, 19), (4, 0), (5, 3), (5, 21)]

def zerosQ7Step14 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 20), (5, 21), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R13_checked : certKeys traceQ7R13 = keysQ7R13 := by decide

theorem traceQ7R13_cutoff_checked : certStepCheck 7 60 keysQ7R13 traceQ7R13.kill.toList zerosQ7Step13 = true := by decide

theorem traceQ7R13_advance_checked : advance traceQ7R13 zerosQ7Step13 = zerosQ7Step14 := by decide

theorem traceQ7R13_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step13, x h = false)
    (hr : rowValue 7 60 traceQ7R13 x = 0 ∨ rowValue 7 60 traceQ7R13 x = 60) :
    ∀ h ∈ zerosQ7Step14, x h = false := by
  have H := certStep_zero 7 60 traceQ7R13 keysQ7R13 keysQ7R13_checked zerosQ7Step13 x hz hr traceQ7R13_cutoff_checked
  rwa [traceQ7R13_advance_checked] at H

def keysQ7R14 : List Key := [(2, 0), (2, 0), (2, 0), (3, 1), (2, 0), (2, 0), (3, 1), (2, 1), (3, 2), (3, 2), (4, 3), (2, 0), (2, 0), (3, 1), (2, 1), (3, 2), (3, 2), (4, 3), (2, 0), (3, 1), (3, 1), (4, 2), (3, 3), (4, 4), (4, 4), (5, 7), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 1), (4, 2), (2, 1), (3, 2), (3, 2), (4, 3), (3, 3), (4, 4), (4, 4), (5, 7), (2, 1), (3, 2), (3, 2), (4, 3), (3, 3), (4, 4), (4, 4), (5, 7), (3, 3), (4, 4), (4, 4), (5, 7), (4, 0), (5, 3), (5, 3)]

def zerosQ7Step15 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 20), (5, 21), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R14_checked : certKeys traceQ7R14 = keysQ7R14 := by decide

theorem traceQ7R14_cutoff_checked : certStepCheck 7 60 keysQ7R14 traceQ7R14.kill.toList zerosQ7Step14 = true := by decide

theorem traceQ7R14_advance_checked : advance traceQ7R14 zerosQ7Step14 = zerosQ7Step15 := by decide

theorem traceQ7R14_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step14, x h = false)
    (hr : rowValue 7 60 traceQ7R14 x = 0 ∨ rowValue 7 60 traceQ7R14 x = 60) :
    ∀ h ∈ zerosQ7Step15, x h = false := by
  have H := certStep_zero 7 60 traceQ7R14 keysQ7R14 keysQ7R14_checked zerosQ7Step14 x hz hr traceQ7R14_cutoff_checked
  rwa [traceQ7R14_advance_checked] at H

def keysQ7R15 : List Key := [(2, 0), (2, 0), (2, 0), (3, 1), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 1), (4, 2), (2, 0), (2, 1), (3, 2), (2, 0), (3, 1), (3, 2), (4, 3), (2, 1), (3, 2), (3, 3), (4, 4), (3, 2), (4, 3), (4, 4), (5, 7), (2, 0), (2, 0), (3, 1), (2, 1), (3, 2), (3, 2), (4, 3), (2, 1), (3, 2), (3, 2), (4, 3), (3, 3), (4, 4), (4, 4), (5, 7), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 7), (5, 10), (3, 4), (4, 5), (4, 9), (5, 12), (4, 9), (5, 12), (5, 19)]

def zerosQ7Step16 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 19), (5, 20), (5, 21), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R15_checked : certKeys traceQ7R15 = keysQ7R15 := by decide

theorem traceQ7R15_cutoff_checked : certStepCheck 7 60 keysQ7R15 traceQ7R15.kill.toList zerosQ7Step15 = true := by decide

theorem traceQ7R15_advance_checked : advance traceQ7R15 zerosQ7Step15 = zerosQ7Step16 := by decide

theorem traceQ7R15_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step15, x h = false)
    (hr : rowValue 7 60 traceQ7R15 x = 0 ∨ rowValue 7 60 traceQ7R15 x = 60) :
    ∀ h ∈ zerosQ7Step16, x h = false := by
  have H := certStep_zero 7 60 traceQ7R15 keysQ7R15 keysQ7R15_checked zerosQ7Step15 x hz hr traceQ7R15_cutoff_checked
  rwa [traceQ7R15_advance_checked] at H

def keysQ7R16 : List Key := [(2, 0), (2, 0), (2, 1), (3, 2), (2, 0), (2, 0), (3, 1), (2, 0), (3, 1), (3, 2), (4, 3), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 9), (5, 12), (2, 0), (2, 1), (3, 2), (2, 1), (3, 2), (3, 4), (4, 5), (2, 1), (3, 2), (3, 3), (4, 4), (3, 3), (4, 4), (4, 9), (5, 12), (2, 1), (3, 2), (3, 4), (4, 5), (3, 4), (4, 5), (4, 10), (5, 13), (3, 0), (4, 1), (4, 8), (5, 11), (4, 8), (5, 11), (5, 22)]

def zerosQ7Step17 : Finset Key := ([(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 15), (5, 16), (5, 17), (5, 18), (5, 19), (5, 20), (5, 21), (5, 22), (5, 23), (5, 24), (5, 25)] : List Key).toFinset

theorem keysQ7R16_checked : certKeys traceQ7R16 = keysQ7R16 := by decide

theorem traceQ7R16_cutoff_checked : certStepCheck 7 60 keysQ7R16 traceQ7R16.kill.toList zerosQ7Step16 = true := by decide

theorem traceQ7R16_advance_checked : advance traceQ7R16 zerosQ7Step16 = zerosQ7Step17 := by decide

theorem traceQ7R16_zero (x : Key → Bool) (hz : ∀ h ∈ zerosQ7Step16, x h = false)
    (hr : rowValue 7 60 traceQ7R16 x = 0 ∨ rowValue 7 60 traceQ7R16 x = 60) :
    ∀ h ∈ zerosQ7Step17, x h = false := by
  have H := certStep_zero 7 60 traceQ7R16 keysQ7R16 keysQ7R16_checked zerosQ7Step16 x hz hr traceQ7R16_cutoff_checked
  rwa [traceQ7R16_advance_checked] at H

theorem traceQ7_all_zero (x : Key → Bool)
    (hmatch : ∀ h ∈ zerosQ7Step0, x h = false)
    (hrow : ∀ i : Fin traceQ7.size, rowValue 7 60 traceQ7[i] x = 0 ∨ rowValue 7 60 traceQ7[i] x = 60) :
    ∀ r i, 2 ≤ r → r+2 ≤ 7 → i < (levelAt r).size → x (r,i) = false := by
  have z0 := hmatch
  have z1 := traceQ7R0_zero x z0 (hrow ⟨0, by decide⟩)
  have z2 := traceQ7R1_zero x z1 (hrow ⟨1, by decide⟩)
  have z3 := traceQ7R2_zero x z2 (hrow ⟨2, by decide⟩)
  have z4 := traceQ7R3_zero x z3 (hrow ⟨3, by decide⟩)
  have z5 := traceQ7R4_zero x z4 (hrow ⟨4, by decide⟩)
  have z6 := traceQ7R5_zero x z5 (hrow ⟨5, by decide⟩)
  have z7 := traceQ7R6_zero x z6 (hrow ⟨6, by decide⟩)
  have z8 := traceQ7R7_zero x z7 (hrow ⟨7, by decide⟩)
  have z9 := traceQ7R8_zero x z8 (hrow ⟨8, by decide⟩)
  have z10 := traceQ7R9_zero x z9 (hrow ⟨9, by decide⟩)
  have z11 := traceQ7R10_zero x z10 (hrow ⟨10, by decide⟩)
  have z12 := traceQ7R11_zero x z11 (hrow ⟨11, by decide⟩)
  have z13 := traceQ7R12_zero x z12 (hrow ⟨12, by decide⟩)
  have z14 := traceQ7R13_zero x z13 (hrow ⟨13, by decide⟩)
  have z15 := traceQ7R14_zero x z14 (hrow ⟨14, by decide⟩)
  have z16 := traceQ7R15_zero x z15 (hrow ⟨15, by decide⟩)
  have z17 := traceQ7R16_zero x z16 (hrow ⟨16, by decide⟩)
  intro r i hr hq hi
  apply z17
  have hrUpper : r ≤ 5 := by omega
  interval_cases r
  · change i < 2 at hi
    interval_cases i <;> decide
  · change i < 5 at hi
    interval_cases i <;> decide
  · change i < 11 at hi
    interval_cases i <;> decide
  · change i < 26 at hi
    interval_cases i <;> decide

end Chouinard
