module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b13

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s56 : segmentCanon 24 (patterns 24 2 3 7) 12 1792 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s57 : segmentCanon 24 (patterns 24 2 3 7) 12 1824 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s58 : segmentCanon 24 (patterns 24 2 3 7) 12 1856 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s59 : segmentCanon 24 (patterns 24 2 3 7) 12 1888 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
