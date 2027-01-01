module
public import problems.chouinard_graphical_balanced.lean.ExtensionFastWorld
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem extensionParent_4_0_checked : extensionParentCheck 4 0 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_1_checked : extensionParentCheck 4 1 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_2_checked : extensionParentCheck 4 2 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_3_checked : extensionParentCheck 4 3 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_4_checked : extensionParentCheck 4 4 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_5_checked : extensionParentCheck 4 5 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_6_checked : extensionParentCheck 4 6 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_7_checked : extensionParentCheck 4 7 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_8_checked : extensionParentCheck 4 8 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_9_checked : extensionParentCheck 4 9 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_10_checked : extensionParentCheck 4 10 (extensionData[4]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_4_all (i : Nat) (hi : i < (levelAt 4).size) : extensionParentCheck 4 i (extensionData[4]?.getD #[]).toList = true := by
  change i<11 at hi
  interval_cases i
  · exact extensionParent_4_0_checked
  · exact extensionParent_4_1_checked
  · exact extensionParent_4_2_checked
  · exact extensionParent_4_3_checked
  · exact extensionParent_4_4_checked
  · exact extensionParent_4_5_checked
  · exact extensionParent_4_6_checked
  · exact extensionParent_4_7_checked
  · exact extensionParent_4_8_checked
  · exact extensionParent_4_9_checked
  · exact extensionParent_4_10_checked
end Chouinard
