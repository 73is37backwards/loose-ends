module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_12_checked : extensionParentCheck 5 12 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 12 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_13_checked : extensionParentCheck 5 13 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 13 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_14_checked : extensionParentCheck 5 14 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 14 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_15_checked : extensionParentCheck 5 15 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 15 _ _ compactKeys5_eq (by decide)
end Chouinard
