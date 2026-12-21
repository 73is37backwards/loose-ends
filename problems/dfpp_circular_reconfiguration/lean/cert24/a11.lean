module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a10

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s44 : segmentCanon 24 (patterns 24 1 2 9) 12 1408 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s45 : segmentCanon 24 (patterns 24 1 2 9) 12 1440 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s46 : segmentCanon 24 (patterns 24 1 2 9) 12 1472 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s47 : segmentCanon 24 (patterns 24 1 2 9) 12 1504 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
