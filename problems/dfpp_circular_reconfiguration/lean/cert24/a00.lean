module

public import problems.dfpp_circular_reconfiguration.lean.frozen_canon

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s00 : segmentCanon 24 (patterns 24 1 2 9) 12 0 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s01 : segmentCanon 24 (patterns 24 1 2 9) 12 32 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s02 : segmentCanon 24 (patterns 24 1 2 9) 12 64 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s03 : segmentCanon 24 (patterns 24 1 2 9) 12 96 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
