module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b11

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s48 : segmentCanon 24 (patterns 24 2 3 7) 12 1536 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s49 : segmentCanon 24 (patterns 24 2 3 7) 12 1568 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s50 : segmentCanon 24 (patterns 24 2 3 7) 12 1600 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s51 : segmentCanon 24 (patterns 24 2 3 7) 12 1632 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
