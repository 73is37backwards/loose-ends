module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert86
open Pack
theorem up0 : Upto Lp tp lp 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)
theorem up1 : Upto Lp tp lp 17 :=
  Upto.step up0 (n := 5) (by decide +kernel)
theorem up2 : Upto Lp tp lp 23 :=
  Upto.step up1 (n := 6) (by decide +kernel)

end ReducedBody.Cert86
