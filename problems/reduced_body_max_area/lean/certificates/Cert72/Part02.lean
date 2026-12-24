module

public import problems.reduced_body_max_area.lean.certificates.Cert72.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert72
open Pack
theorem up6 : Upto Lp tp lp 52 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 58 :=
  Upto.step up6 (n := 6) (by decide +kernel)
theorem um0 : Upto Lm tm lm 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)

end ReducedBody.Cert72
