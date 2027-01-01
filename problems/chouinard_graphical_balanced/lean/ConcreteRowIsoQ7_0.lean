module
public import problems.chouinard_graphical_balanced.lean.FastIso
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace7

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem traceQ7R0_checked : (traceQ7R0.subsets.toList).all (rowEntryCheck traceQ7R0.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R1_checked : (traceQ7R1.subsets.toList).all (rowEntryCheck traceQ7R1.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R2_checked : (traceQ7R2.subsets.toList).all (rowEntryCheck traceQ7R2.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R3_checked : (traceQ7R3.subsets.toList).all (rowEntryCheck traceQ7R3.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R4_checked : (traceQ7R4.subsets.toList).all (rowEntryCheck traceQ7R4.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R5_checked : (traceQ7R5.subsets.toList).all (rowEntryCheck traceQ7R5.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R6_checked : (traceQ7R6.subsets.toList).all (rowEntryCheck traceQ7R6.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R7_checked : (traceQ7R7.subsets.toList).all (rowEntryCheck traceQ7R7.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R8_checked : (traceQ7R8.subsets.toList).all (rowEntryCheck traceQ7R8.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R9_checked : (traceQ7R9.subsets.toList).all (rowEntryCheck traceQ7R9.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R10_checked : (traceQ7R10.subsets.toList).all (rowEntryCheck traceQ7R10.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R11_checked : (traceQ7R11.subsets.toList).all (rowEntryCheck traceQ7R11.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R12_checked : (traceQ7R12.subsets.toList).all (rowEntryCheck traceQ7R12.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R13_checked : (traceQ7R13.subsets.toList).all (rowEntryCheck traceQ7R13.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R14_checked : (traceQ7R14.subsets.toList).all (rowEntryCheck traceQ7R14.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R15_checked : (traceQ7R15.subsets.toList).all (rowEntryCheck traceQ7R15.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

theorem traceQ7R16_checked : (traceQ7R16.subsets.toList).all (rowEntryCheck traceQ7R16.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    · decide

end Chouinard
