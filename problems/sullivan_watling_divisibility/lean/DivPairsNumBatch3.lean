module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c800_302 : chunk 800 0 302 20 = 156426224352 := by decide
theorem c800_322 : chunk 800 0 322 20 = 138177614461 := by decide
theorem c800_342 : chunk 800 0 342 20 = 123508019395 := by decide
theorem c800_362 : chunk 800 0 362 20 = 107989504828 := by decide
theorem c800_382 : chunk 800 0 382 20 = 98934326087 := by decide
end DivPairsKernel
