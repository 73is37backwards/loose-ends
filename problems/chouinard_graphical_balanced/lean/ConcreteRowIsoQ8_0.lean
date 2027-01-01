module
public import problems.chouinard_graphical_balanced.lean.FastIso
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace8

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem traceQ8R0_checked : (traceQ8R0.subsets.toList).all (rowEntryCheck traceQ8R0.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R1_checked : (traceQ8R1.subsets.toList).all (rowEntryCheck traceQ8R1.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R2_checked : (traceQ8R2.subsets.toList).all (rowEntryCheck traceQ8R2.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R3_checked : (traceQ8R3.subsets.toList).all (rowEntryCheck traceQ8R3.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R4_checked : (traceQ8R4.subsets.toList).all (rowEntryCheck traceQ8R4.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R5_checked : (traceQ8R5.subsets.toList).all (rowEntryCheck traceQ8R5.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R6_checked : (traceQ8R6.subsets.toList).all (rowEntryCheck traceQ8R6.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R7_checked : (traceQ8R7.subsets.toList).all (rowEntryCheck traceQ8R7.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R8_checked : (traceQ8R8.subsets.toList).all (rowEntryCheck traceQ8R8.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R9_checked : (traceQ8R9.subsets.toList).all (rowEntryCheck traceQ8R9.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R10_checked : (traceQ8R10.subsets.toList).all (rowEntryCheck traceQ8R10.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R11_checked : (traceQ8R11.subsets.toList).all (rowEntryCheck traceQ8R11.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R12_checked : (traceQ8R12.subsets.toList).all (rowEntryCheck traceQ8R12.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R13_checked : (traceQ8R13.subsets.toList).all (rowEntryCheck traceQ8R13.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R14_checked : (traceQ8R14.subsets.toList).all (rowEntryCheck traceQ8R14.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

theorem traceQ8R15_checked : (traceQ8R15.subsets.toList).all (rowEntryCheck traceQ8R15.graph) = true := by
  apply rowEntriesFast_sound
  apply cert_all_take_drop _ _ 20
  · decide
  ·
    apply cert_all_take_drop _ _ 20
    · decide
    ·
      apply cert_all_take_drop _ _ 20
      · decide
      ·
        apply cert_all_take_drop _ _ 20
        · decide
        ·
          apply cert_all_take_drop _ _ 20
          · decide
          · decide

end Chouinard
