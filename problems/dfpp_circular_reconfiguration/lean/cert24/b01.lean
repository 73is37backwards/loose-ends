module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b00

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s04 : segmentCanon 24 (patterns 24 2 3 7) 12 128 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s05 : segmentCanon 24 (patterns 24 2 3 7) 12 160 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s06 : segmentCanon 24 (patterns 24 2 3 7) 12 192 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s07 : segmentCanon 24 (patterns 24 2 3 7) 12 224 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
