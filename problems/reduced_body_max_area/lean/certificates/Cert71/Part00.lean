module

public import problems.reduced_body_max_area.lean.certificates.Cert71.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert71
open Pack
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 39 :=
  Upto.step up1 (n := 28) (by decide +kernel)

end ReducedBody.Cert71
