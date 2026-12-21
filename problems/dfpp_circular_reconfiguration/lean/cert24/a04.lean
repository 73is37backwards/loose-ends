module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a03

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s16 : segmentCanon 24 (patterns 24 1 2 9) 12 512 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s17 : segmentCanon 24 (patterns 24 1 2 9) 12 544 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s18 : segmentCanon 24 (patterns 24 1 2 9) 12 576 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s19 : segmentCanon 24 (patterns 24 1 2 9) 12 608 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
