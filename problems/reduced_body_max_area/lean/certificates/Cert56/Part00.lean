module

public import problems.reduced_body_max_area.lean.certificates.Cert56.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert56
open Pack
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 14 :=
  Upto.step up0 (n := 7) (by decide +kernel)
theorem up2 : Upto Lp tp lp 18 :=
  Upto.step up1 (n := 4) (by decide +kernel)

end ReducedBody.Cert56
