module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b09

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s40 : segmentCanon 24 (patterns 24 2 3 7) 12 1280 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s41 : segmentCanon 24 (patterns 24 2 3 7) 12 1312 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s42 : segmentCanon 24 (patterns 24 2 3 7) 12 1344 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s43 : segmentCanon 24 (patterns 24 2 3 7) 12 1376 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
