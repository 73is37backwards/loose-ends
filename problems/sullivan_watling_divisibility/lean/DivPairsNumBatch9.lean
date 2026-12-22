module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c200_102 : chunk 200 7 102 20 = 839939269675 := by decide
theorem c200_122 : chunk 200 7 122 20 = 618157674852 := by decide
theorem c200_142 : chunk 200 7 142 20 = 454526746200 := by decide
theorem c200_162 : chunk 200 7 162 20 = 385477576726 := by decide
theorem c200_182 : chunk 200 7 182 19 = 270760764135 := by decide
end DivPairsKernel
