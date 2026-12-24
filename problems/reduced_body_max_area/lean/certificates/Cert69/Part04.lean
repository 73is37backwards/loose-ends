module

public import problems.reduced_body_max_area.lean.certificates.Cert69.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert69
open Pack
theorem up12 : Upto Lp tp lp 52 :=
  Upto.step up11 (n := 29) (by decide +kernel)
theorem um0 : Upto Lm tm lm 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem um1 : Upto Lm tm lm 11 :=
  Upto.step um0 (n := 5) (by decide +kernel)

end ReducedBody.Cert69
