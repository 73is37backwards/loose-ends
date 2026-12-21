module

public import problems.dfpp_circular_reconfiguration.lean.cert24.a08

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24A
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s36 : segmentCanon 24 (patterns 24 1 2 9) 12 1152 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s37 : segmentCanon 24 (patterns 24 1 2 9) 12 1184 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s38 : segmentCanon 24 (patterns 24 1 2 9) 12 1216 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s39 : segmentCanon 24 (patterns 24 1 2 9) 12 1248 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24A
