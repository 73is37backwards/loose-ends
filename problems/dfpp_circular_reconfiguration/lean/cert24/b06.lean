module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b05

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s24 : segmentCanon 24 (patterns 24 2 3 7) 12 768 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s25 : segmentCanon 24 (patterns 24 2 3 7) 12 800 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s26 : segmentCanon 24 (patterns 24 2 3 7) 12 832 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s27 : segmentCanon 24 (patterns 24 2 3 7) 12 864 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
