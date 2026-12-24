module

public import problems.reduced_body_max_area.lean.certificates.Cert78.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert78
open Pack
theorem up0 : Upto Lp tp lp 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)
theorem up1 : Upto Lp tp lp 55 :=
  Upto.step up0 (n := 15) (by decide +kernel)
theorem um0 : Upto Lm tm lm 17 :=
  Upto.step Upto.zero (n := 17) (by decide +kernel)

end ReducedBody.Cert78
