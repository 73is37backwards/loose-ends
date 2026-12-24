module

public import problems.reduced_body_max_area.lean.certificates.Cert58.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert58
open Pack
theorem up0 : Upto Lp tp lp 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem up1 : Upto Lp tp lp 6 :=
  Upto.step up0 (n := 3) (by decide +kernel)
theorem up2 : Upto Lp tp lp 11 :=
  Upto.step up1 (n := 5) (by decide +kernel)

end ReducedBody.Cert58
