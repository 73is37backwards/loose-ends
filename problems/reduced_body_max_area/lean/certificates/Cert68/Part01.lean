module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem up3 : Upto Lp tp lp 10 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 14 :=
  Upto.step up3 (n := 4) (by decide +kernel)
theorem up5 : Upto Lp tp lp 15 :=
  Upto.step up4 (n := 1) (by decide +kernel)

end ReducedBody.Cert68
