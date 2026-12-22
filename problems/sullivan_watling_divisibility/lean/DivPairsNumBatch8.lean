module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c200_2 : chunk 200 7 2 20 = 422439445421071 := by decide
theorem c200_22 : chunk 200 7 22 20 = 18435161353279 := by decide
theorem c200_42 : chunk 200 7 42 20 = 5577772385718 := by decide
theorem c200_62 : chunk 200 7 62 20 = 2561118297986 := by decide
theorem c200_82 : chunk 200 7 82 20 = 1582849985615 := by decide
end DivPairsKernel
