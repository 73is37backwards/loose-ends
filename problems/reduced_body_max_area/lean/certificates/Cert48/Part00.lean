module

public import problems.reduced_body_max_area.lean.certificates.Cert48.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert48
open Pack
theorem up0 : Upto Lp tp lp 16 :=
  Upto.step Upto.zero (n := 16) (by decide +kernel)
theorem up1 : Upto Lp tp lp 17 :=
  Upto.step up0 (n := 1) (by decide +kernel)
theorem up2 : Upto Lp tp lp 20 :=
  Upto.step up1 (n := 3) (by decide +kernel)

end ReducedBody.Cert48
