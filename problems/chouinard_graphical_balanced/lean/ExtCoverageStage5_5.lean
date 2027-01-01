module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_20_checked : extensionParentCheck 5 20 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 20 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_21_checked : extensionParentCheck 5 21 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 21 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_22_checked : extensionParentCheck 5 22 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 22 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_23_checked : extensionParentCheck 5 23 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 23 _ _ compactKeys5_eq (by decide)
end Chouinard
