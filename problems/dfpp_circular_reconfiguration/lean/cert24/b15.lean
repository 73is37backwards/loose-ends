module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b14

/-! Kernel certificates for one interval of prefixes of the 24-vertex pattern. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s60 : segmentCanon 24 (patterns 24 2 3 7) 12 1920 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s61 : segmentCanon 24 (patterns 24 2 3 7) 12 1952 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s62 : segmentCanon 24 (patterns 24 2 3 7) 12 1984 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem s63 : segmentCanon 24 (patterns 24 2 3 7) 12 2016 32 = true := by decide +kernel

end PiecewiseRamseyFinite.Quad24B
