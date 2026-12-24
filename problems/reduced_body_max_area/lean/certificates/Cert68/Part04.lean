module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem up12 : Upto Lp tp lp 48 :=
  Upto.step up11 (n := 1) (by decide +kernel)
theorem up13 : Upto Lp tp lp 49 :=
  Upto.step up12 (n := 1) (by decide +kernel)
theorem up14 : Upto Lp tp lp 53 :=
  Upto.step up13 (n := 4) (by decide +kernel)

end ReducedBody.Cert68
