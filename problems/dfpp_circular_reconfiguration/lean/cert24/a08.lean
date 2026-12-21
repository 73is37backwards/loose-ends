module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a07

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s32 : segmentCanon 24 (patterns 24 1 2 9) 12 1024 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s33 : segmentCanon 24 (patterns 24 1 2 9) 12 1056 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s34 : segmentCanon 24 (patterns 24 1 2 9) 12 1088 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s35 : segmentCanon 24 (patterns 24 1 2 9) 12 1120 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
