module
public import problems.chouinard_graphical_balanced.lean.ExtensionFastWorld
public import problems.chouinard_graphical_balanced.lean.ConcreteExtensions
@[expose] public section
namespace Chouinard
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem extensionParent_3_0_checked : extensionParentCheck 3 0 (extensionData[3]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_3_1_checked : extensionParentCheck 3 1 (extensionData[3]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_3_2_checked : extensionParentCheck 3 2 (extensionData[3]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_3_3_checked : extensionParentCheck 3 3 (extensionData[3]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_3_4_checked : extensionParentCheck 3 4 (extensionData[3]?.getD #[]).toList = true := extensionParentFastSmall_sound _ _ _ (by decide)
theorem extensionParent_3_all (i : Nat) (hi : i < (levelAt 3).size) : extensionParentCheck 3 i (extensionData[3]?.getD #[]).toList = true := by
  change i<5 at hi
  interval_cases i
  · exact extensionParent_3_0_checked
  · exact extensionParent_3_1_checked
  · exact extensionParent_3_2_checked
  · exact extensionParent_3_3_checked
  · exact extensionParent_3_4_checked
end Chouinard
