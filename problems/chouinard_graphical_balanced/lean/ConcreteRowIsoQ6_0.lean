module
public import problems.chouinard_graphical_balanced.lean.FastIso
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace6

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem traceQ6R0_checked : (traceQ6R0.subsets.toList).all (rowEntryCheck traceQ6R0.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

theorem traceQ6R1_checked : (traceQ6R1.subsets.toList).all (rowEntryCheck traceQ6R1.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

theorem traceQ6R2_checked : (traceQ6R2.subsets.toList).all (rowEntryCheck traceQ6R2.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

theorem traceQ6R3_checked : (traceQ6R3.subsets.toList).all (rowEntryCheck traceQ6R3.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

theorem traceQ6R4_checked : (traceQ6R4.subsets.toList).all (rowEntryCheck traceQ6R4.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

theorem traceQ6R5_checked : (traceQ6R5.subsets.toList).all (rowEntryCheck traceQ6R5.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

theorem traceQ6R6_checked : (traceQ6R6.subsets.toList).all (rowEntryCheck traceQ6R6.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  · decide

end Chouinard
