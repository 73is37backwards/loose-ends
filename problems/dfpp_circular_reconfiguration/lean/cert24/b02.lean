module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b01

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s08 : segmentCanon 24 (patterns 24 2 3 7) 12 256 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s09 : segmentCanon 24 (patterns 24 2 3 7) 12 288 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s10 : segmentCanon 24 (patterns 24 2 3 7) 12 320 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s11 : segmentCanon 24 (patterns 24 2 3 7) 12 352 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
