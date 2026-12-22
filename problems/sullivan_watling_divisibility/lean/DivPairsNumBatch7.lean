module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c800_702 : chunk 800 0 702 20 = 23778833048 := by decide
theorem c800_722 : chunk 800 0 722 20 = 22451949659 := by decide
theorem c800_742 : chunk 800 0 742 20 = 21856217776 := by decide
theorem c800_762 : chunk 800 0 762 20 = 20290635791 := by decide
theorem c800_782 : chunk 800 0 782 19 = 18142826652 := by decide
end DivPairsKernel
