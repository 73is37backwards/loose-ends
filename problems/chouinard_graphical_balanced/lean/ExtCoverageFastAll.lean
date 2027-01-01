module
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage0
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage1
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage2
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage3
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage4
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
theorem extensionParent_all (r : Nat) (hr : r<6) (i : Nat) (hi : i < (levelAt r).size) : extensionParentCheck r i (extensionData[r]?.getD #[]).toList = true := by
  interval_cases r
  · exact extensionParent_0_all i hi
  · exact extensionParent_1_all i hi
  · exact extensionParent_2_all i hi
  · exact extensionParent_3_all i hi
  · exact extensionParent_4_all i hi
  · exact extensionParent_5_all i hi
end Chouinard
