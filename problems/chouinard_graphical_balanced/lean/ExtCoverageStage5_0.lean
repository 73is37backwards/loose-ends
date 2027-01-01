module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_0_checked : extensionParentCheck 5 0 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 0 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_1_checked : extensionParentCheck 5 1 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 1 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_2_checked : extensionParentCheck 5 2 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 2 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_3_checked : extensionParentCheck 5 3 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 3 _ _ compactKeys5_eq (by decide)
end Chouinard
