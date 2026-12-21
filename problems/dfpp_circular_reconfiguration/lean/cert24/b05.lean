module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b04

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s20 : segmentCanon 24 (patterns 24 2 3 7) 12 640 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s21 : segmentCanon 24 (patterns 24 2 3 7) 12 672 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s22 : segmentCanon 24 (patterns 24 2 3 7) 12 704 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s23 : segmentCanon 24 (patterns 24 2 3 7) 12 736 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
