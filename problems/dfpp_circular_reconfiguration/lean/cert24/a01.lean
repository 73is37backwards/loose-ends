module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a00

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s04 : segmentCanon 24 (patterns 24 1 2 9) 12 128 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s05 : segmentCanon 24 (patterns 24 1 2 9) 12 160 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s06 : segmentCanon 24 (patterns 24 1 2 9) 12 192 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s07 : segmentCanon 24 (patterns 24 1 2 9) 12 224 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
