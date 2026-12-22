module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c800_202 : chunk 800 0 202 20 = 366140486755 := by decide
theorem c800_222 : chunk 800 0 222 20 = 312829171093 := by decide
theorem c800_242 : chunk 800 0 242 20 = 254422384532 := by decide
theorem c800_262 : chunk 800 0 262 20 = 214700542806 := by decide
theorem c800_282 : chunk 800 0 282 20 = 176505945004 := by decide
end DivPairsKernel
