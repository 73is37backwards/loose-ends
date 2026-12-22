module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumericalKernel

@[expose] public section
namespace DivPairsKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c800_502 : chunk 800 0 502 20 = 46905214125 := by decide
theorem c800_522 : chunk 800 0 522 20 = 42779584924 := by decide
theorem c800_542 : chunk 800 0 542 20 = 39156564861 := by decide
theorem c800_562 : chunk 800 0 562 20 = 37873521404 := by decide
theorem c800_582 : chunk 800 0 582 20 = 34947043760 := by decide
end DivPairsKernel
