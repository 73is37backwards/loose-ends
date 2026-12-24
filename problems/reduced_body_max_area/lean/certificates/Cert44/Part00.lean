module

public import problems.reduced_body_max_area.lean.certificates.Cert44.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert44
open Pack
theorem up0 : Upto Lp tp lp 16 :=
  Upto.step Upto.zero (n := 16) (by decide +kernel)
theorem up1 : Upto Lp tp lp 21 :=
  Upto.step up0 (n := 5) (by decide +kernel)
theorem um0 : Upto Lm tm lm 21 :=
  Upto.step Upto.zero (n := 21) (by decide +kernel)

end ReducedBody.Cert44
