module
public import problems.chouinard_graphical_balanced.lean.FastIso
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace8

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem traceQ8R16_checked : (traceQ8R16.subsets.toList).all (rowEntryCheck traceQ8R16.graph) = true := by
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

theorem traceQ8R17_checked : (traceQ8R17.subsets.toList).all (rowEntryCheck traceQ8R17.graph) = true := by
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

theorem traceQ8R18_checked : (traceQ8R18.subsets.toList).all (rowEntryCheck traceQ8R18.graph) = true := by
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

theorem traceQ8R19_checked : (traceQ8R19.subsets.toList).all (rowEntryCheck traceQ8R19.graph) = true := by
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

theorem traceQ8R20_checked : (traceQ8R20.subsets.toList).all (rowEntryCheck traceQ8R20.graph) = true := by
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

theorem traceQ8R21_checked : (traceQ8R21.subsets.toList).all (rowEntryCheck traceQ8R21.graph) = true := by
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

theorem traceQ8R22_checked : (traceQ8R22.subsets.toList).all (rowEntryCheck traceQ8R22.graph) = true := by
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

theorem traceQ8R23_checked : (traceQ8R23.subsets.toList).all (rowEntryCheck traceQ8R23.graph) = true := by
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

theorem traceQ8R24_checked : (traceQ8R24.subsets.toList).all (rowEntryCheck traceQ8R24.graph) = true := by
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

theorem traceQ8R25_checked : (traceQ8R25.subsets.toList).all (rowEntryCheck traceQ8R25.graph) = true := by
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

theorem traceQ8R26_checked : (traceQ8R26.subsets.toList).all (rowEntryCheck traceQ8R26.graph) = true := by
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

theorem traceQ8R27_checked : (traceQ8R27.subsets.toList).all (rowEntryCheck traceQ8R27.graph) = true := by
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

theorem traceQ8R28_checked : (traceQ8R28.subsets.toList).all (rowEntryCheck traceQ8R28.graph) = true := by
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

theorem traceQ8R29_checked : (traceQ8R29.subsets.toList).all (rowEntryCheck traceQ8R29.graph) = true := by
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

theorem traceQ8R30_checked : (traceQ8R30.subsets.toList).all (rowEntryCheck traceQ8R30.graph) = true := by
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

theorem traceQ8R31_checked : (traceQ8R31.subsets.toList).all (rowEntryCheck traceQ8R31.graph) = true := by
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
