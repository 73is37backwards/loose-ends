module

public import problems.dfpp_circular_reconfiguration.lean.frozen_reflection

/-! Frozen-core certificates for the smaller cyclic patterns. -/

@[expose] public section

namespace PiecewiseRamseyFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked8 : verified 8 (patterns 8 1 1 2) = true := by decide +kernel

theorem core8 (w : Fin 8 → Bool) (h : Proper (graph 8 (patterns 8 1 1 2)) w) :
    ∃ S, FrozenCore (graph 8 (patterns 8 1 1 2)) w S :=
  core_of_verified (by decide) checked8 w h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked14 : verified 14 (patterns 14 1 2 4) = true := by decide +kernel

theorem core14 (w : Fin 14 → Bool) (h : Proper (graph 14 (patterns 14 1 2 4)) w) :
    ∃ S, FrozenCore (graph 14 (patterns 14 1 2 4)) w S :=
  core_of_verified (by decide) checked14 w h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked16 : verified 16 (patterns 16 1 2 5) = true := by decide +kernel

theorem core16 (w : Fin 16 → Bool) (h : Proper (graph 16 (patterns 16 1 2 5)) w) :
    ∃ S, FrozenCore (graph 16 (patterns 16 1 2 5)) w S :=
  core_of_verified (by decide) checked16 w h

end PiecewiseRamseyFinite
