module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b10

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s44 : segmentCanon 24 (patterns 24 2 3 7) 12 1408 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s45 : segmentCanon 24 (patterns 24 2 3 7) 12 1440 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s46 : segmentCanon 24 (patterns 24 2 3 7) 12 1472 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s47 : segmentCanon 24 (patterns 24 2 3 7) 12 1504 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
