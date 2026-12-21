module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b02

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s12 : segmentCanon 24 (patterns 24 2 3 7) 12 384 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s13 : segmentCanon 24 (patterns 24 2 3 7) 12 416 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s14 : segmentCanon 24 (patterns 24 2 3 7) 12 448 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s15 : segmentCanon 24 (patterns 24 2 3 7) 12 480 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
