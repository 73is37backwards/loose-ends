module

public import problems.reduced_body_max_area.lean.certificates.Cert59.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert59
open Pack
theorem up6 : Upto Lp tp lp 35 :=
  Upto.step up5 (n := 16) (by decide +kernel)
theorem up7 : Upto Lp tp lp 36 :=
  Upto.step up6 (n := 1) (by decide +kernel)
theorem um0 : Upto Lm tm lm 36 :=
  Upto.step Upto.zero (n := 36) (by decide +kernel)

end ReducedBody.Cert59
