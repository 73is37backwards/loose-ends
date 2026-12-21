module

public import problems.dfpp_circular_reconfiguration.lean.cert24.b00
public import problems.dfpp_circular_reconfiguration.lean.cert24.b01
public import problems.dfpp_circular_reconfiguration.lean.cert24.b02
public import problems.dfpp_circular_reconfiguration.lean.cert24.b03
public import problems.dfpp_circular_reconfiguration.lean.cert24.b04
public import problems.dfpp_circular_reconfiguration.lean.cert24.b05
public import problems.dfpp_circular_reconfiguration.lean.cert24.b06
public import problems.dfpp_circular_reconfiguration.lean.cert24.b07
public import problems.dfpp_circular_reconfiguration.lean.cert24.b08
public import problems.dfpp_circular_reconfiguration.lean.cert24.b09
public import problems.dfpp_circular_reconfiguration.lean.cert24.b10
public import problems.dfpp_circular_reconfiguration.lean.cert24.b11
public import problems.dfpp_circular_reconfiguration.lean.cert24.b12
public import problems.dfpp_circular_reconfiguration.lean.cert24.b13
public import problems.dfpp_circular_reconfiguration.lean.cert24.b14
public import problems.dfpp_circular_reconfiguration.lean.cert24.b15

/-! Assemble the finite certificate over all normalised prefixes. -/

@[expose] public section

namespace PiecewiseRamseyFinite.Quad24B

private theorem byIndex (i : Nat) (hi : i < 64) : segmentCanon 24 (patterns 24 2 3 7) 12 (i*32) 32 = true := by
  interval_cases i
  · exact s00
  · exact s01
  · exact s02
  · exact s03
  · exact s04
  · exact s05
  · exact s06
  · exact s07
  · exact s08
  · exact s09
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · exact s27
  · exact s28
  · exact s29
  · exact s30
  · exact s31
  · exact s32
  · exact s33
  · exact s34
  · exact s35
  · exact s36
  · exact s37
  · exact s38
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · exact s43
  · exact s44
  · exact s45
  · exact s46
  · exact s47
  · exact s48
  · exact s49
  · exact s50
  · exact s51
  · exact s52
  · exact s53
  · exact s54
  · exact s55
  · exact s56
  · exact s57
  · exact s58
  · exact s59
  · exact s60
  · exact s61
  · exact s62
  · exact s63

theorem allCodes (p : Nat) (hp : p < 2^11) : splitCanon 24 (patterns 24 2 3 7) 12 p = true := by
  norm_num at hp
  have h : p / 32 < 64 := by omega
  exact member_segment_canon (byIndex (p/32) h) (by omega) (by omega)

theorem core_of_invariance (inv : ∀ j : Fin 24, ∀ e∈graph 24 (patterns 24 2 3 7),
    e.map (turn j).toEmbedding ∈ graph 24 (patterns 24 2 3 7))
    (w : Fin 24 → Bool) (hw : Proper (graph 24 (patterns 24 2 3 7)) w) :
    ∃ S, FrozenCore (graph 24 (patterns 24 2 3 7)) w S :=
  core_of_prefix_canon (by decide) 11 (by decide) allCodes inv w hw

end PiecewiseRamseyFinite.Quad24B
