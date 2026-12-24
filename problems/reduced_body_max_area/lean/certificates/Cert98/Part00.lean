module

public import problems.reduced_body_max_area.lean.certificates.Cert98.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert98
open Pack
theorem up0 : Upto Lp tp lp 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)
theorem up1 : Upto Lp tp lp 24 :=
  Upto.step up0 (n := 12) (by decide +kernel)
theorem up2 : Upto Lp tp lp 64 :=
  Upto.step up1 (n := 40) (by decide +kernel)

end ReducedBody.Cert98
