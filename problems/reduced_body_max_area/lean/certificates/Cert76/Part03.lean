module

public import problems.reduced_body_max_area.lean.certificates.Cert76.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert76
open Pack
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 51 :=
  Upto.step um0 (n := 40) (by decide +kernel)
theorem um2 : Upto Lm tm lm 55 :=
  Upto.step um1 (n := 4) (by decide +kernel)

end ReducedBody.Cert76
