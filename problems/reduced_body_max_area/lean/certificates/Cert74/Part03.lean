module

public import problems.reduced_body_max_area.lean.certificates.Cert74.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert74
open Pack
theorem up9 : Upto Lp tp lp 58 :=
  Upto.step up8 (n := 4) (by decide +kernel)
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 17 :=
  Upto.step um0 (n := 6) (by decide +kernel)

end ReducedBody.Cert74
