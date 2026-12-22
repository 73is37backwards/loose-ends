module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c800_2 : chunk 800 0 2 20 = 458923496115594 := by decide
theorem c800_22 : chunk 800 0 22 20 = 21539038684435 := by decide
theorem c800_42 : chunk 800 0 42 20 = 7373334650942 := by decide
theorem c800_62 : chunk 800 0 62 20 = 3657800190477 := by decide
theorem c800_82 : chunk 800 0 82 20 = 2245229749499 := by decide
end DivPairsKernel
