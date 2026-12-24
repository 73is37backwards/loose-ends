module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part04

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem up15 : Upto Lp tp lp 54 :=
  Upto.step up14 (n := 1) (by decide +kernel)
theorem um0 : Upto Lm tm lm 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)
theorem um1 : Upto Lm tm lm 44 :=
  Upto.step um0 (n := 4) (by decide +kernel)

end ReducedBody.Cert68
