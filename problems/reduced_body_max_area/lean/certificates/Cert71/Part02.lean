module

public import problems.reduced_body_max_area.lean.certificates.Cert71.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert71
open Pack
theorem up6 : Upto Lp tp lp 43 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 48 :=
  Upto.step up6 (n := 5) (by decide +kernel)
theorem um0 : Upto Lm tm lm 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)

end ReducedBody.Cert71
