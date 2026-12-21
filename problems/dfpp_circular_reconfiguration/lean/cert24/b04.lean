module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b03

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s16 : segmentCanon 24 (patterns 24 2 3 7) 12 512 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s17 : segmentCanon 24 (patterns 24 2 3 7) 12 544 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s18 : segmentCanon 24 (patterns 24 2 3 7) 12 576 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s19 : segmentCanon 24 (patterns 24 2 3 7) 12 608 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
