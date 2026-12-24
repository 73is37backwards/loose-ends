module

public import problems.reduced_body_max_area.lean.certificates.Cert74.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert74
open Pack
theorem up0 : Upto Lp tp lp 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem up1 : Upto Lp tp lp 23 :=
  Upto.step up0 (n := 12) (by decide +kernel)
theorem up2 : Upto Lp tp lp 32 :=
  Upto.step up1 (n := 9) (by decide +kernel)

end ReducedBody.Cert74
