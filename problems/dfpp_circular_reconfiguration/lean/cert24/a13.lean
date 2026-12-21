module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a12

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s52 : segmentCanon 24 (patterns 24 1 2 9) 12 1664 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s53 : segmentCanon 24 (patterns 24 1 2 9) 12 1696 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s54 : segmentCanon 24 (patterns 24 1 2 9) 12 1728 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s55 : segmentCanon 24 (patterns 24 1 2 9) 12 1760 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
