module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a06

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s28 : segmentCanon 24 (patterns 24 1 2 9) 12 896 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s29 : segmentCanon 24 (patterns 24 1 2 9) 12 928 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s30 : segmentCanon 24 (patterns 24 1 2 9) 12 960 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s31 : segmentCanon 24 (patterns 24 1 2 9) 12 992 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
