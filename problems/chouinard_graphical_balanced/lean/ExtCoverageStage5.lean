module
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_0
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_1
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_2
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_3
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_4
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_5
public import problems.chouinard_graphical_balanced.lean.ExtCoverageStage5_6
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
theorem extensionParent_5_all (i : Nat) (hi : i < (levelAt 5).size) : extensionParentCheck 5 i (extensionData[5]?.getD #[]).toList = true := by
  change i<26 at hi
  interval_cases i
  · exact extensionParent_5_0_checked
  · exact extensionParent_5_1_checked
  · exact extensionParent_5_2_checked
  · exact extensionParent_5_3_checked
  · exact extensionParent_5_4_checked
  · exact extensionParent_5_5_checked
  · exact extensionParent_5_6_checked
  · exact extensionParent_5_7_checked
  · exact extensionParent_5_8_checked
  · exact extensionParent_5_9_checked
  · exact extensionParent_5_10_checked
  · exact extensionParent_5_11_checked
  · exact extensionParent_5_12_checked
  · exact extensionParent_5_13_checked
  · exact extensionParent_5_14_checked
  · exact extensionParent_5_15_checked
  · exact extensionParent_5_16_checked
  · exact extensionParent_5_17_checked
  · exact extensionParent_5_18_checked
  · exact extensionParent_5_19_checked
  · exact extensionParent_5_20_checked
  · exact extensionParent_5_21_checked
  · exact extensionParent_5_22_checked
  · exact extensionParent_5_23_checked
  · exact extensionParent_5_24_checked
  · exact extensionParent_5_25_checked
end Chouinard
