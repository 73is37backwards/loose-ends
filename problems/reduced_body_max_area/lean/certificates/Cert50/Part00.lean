module

public import problems.reduced_body_max_area.lean.certificates.Cert50.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert50
open Pack
theorem up0 : Upto Lp tp lp 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem up1 : Upto Lp tp lp 22 :=
  Upto.step up0 (n := 11) (by decide +kernel)
theorem up2 : Upto Lp tp lp 23 :=
  Upto.step up1 (n := 1) (by decide +kernel)

end ReducedBody.Cert50
