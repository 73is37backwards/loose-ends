module

public import problems.reduced_body_max_area.lean.certificates.Cert80.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert80
open Pack
theorem up6 : Upto Lp tp lp 66 :=
  Upto.step up5 (n := 5) (by decide +kernel)
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 23 :=
  Upto.step um0 (n := 12) (by decide +kernel)

end ReducedBody.Cert80
