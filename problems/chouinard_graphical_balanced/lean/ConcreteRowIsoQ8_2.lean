module
public import problems.chouinard_graphical_balanced.lean.FastIso
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import problems.chouinard_graphical_balanced.lean.ConcreteBatchProof
public import problems.chouinard_graphical_balanced.lean.ConcreteTrace8

@[expose] public section
namespace Chouinard

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem traceQ8R32_checked : (traceQ8R32.subsets.toList).all (rowEntryCheck traceQ8R32.graph) = true := by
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

theorem traceQ8R33_checked : (traceQ8R33.subsets.toList).all (rowEntryCheck traceQ8R33.graph) = true := by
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

theorem traceQ8R34_checked : (traceQ8R34.subsets.toList).all (rowEntryCheck traceQ8R34.graph) = true := by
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

theorem traceQ8R35_checked : (traceQ8R35.subsets.toList).all (rowEntryCheck traceQ8R35.graph) = true := by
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

theorem traceQ8R36_checked : (traceQ8R36.subsets.toList).all (rowEntryCheck traceQ8R36.graph) = true := by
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

theorem traceQ8R37_checked : (traceQ8R37.subsets.toList).all (rowEntryCheck traceQ8R37.graph) = true := by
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

theorem traceQ8R38_checked : (traceQ8R38.subsets.toList).all (rowEntryCheck traceQ8R38.graph) = true := by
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

theorem traceQ8R39_checked : (traceQ8R39.subsets.toList).all (rowEntryCheck traceQ8R39.graph) = true := by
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

theorem traceQ8R40_checked : (traceQ8R40.subsets.toList).all (rowEntryCheck traceQ8R40.graph) = true := by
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
