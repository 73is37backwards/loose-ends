module
public import problems.chouinard_graphical_balanced.lean.ExtensionCompactData
@[expose] public section
namespace Chouinard
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem extensionParent_5_16_checked : extensionParentCheck 5 16 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 16 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_17_checked : extensionParentCheck 5 17 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 17 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_18_checked : extensionParentCheck 5 18 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 18 _ _ compactKeys5_eq (by decide)
theorem extensionParent_5_19_checked : extensionParentCheck 5 19 (extensionData[5]?.getD #[]).toList = true := compactParentCheck_sound 5 19 _ _ compactKeys5_eq (by decide)
end Chouinard
