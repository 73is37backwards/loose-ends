module

public import problems.reduced_body_max_area.lean.certificates.Cert80.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert80
open Pack
theorem up3 : Upto Lp tp lp 48 :=
  Upto.step up2 (n := 31) (by decide +kernel)
theorem up4 : Upto Lp tp lp 59 :=
  Upto.step up3 (n := 11) (by decide +kernel)
theorem up5 : Upto Lp tp lp 61 :=
  Upto.step up4 (n := 2) (by decide +kernel)

end ReducedBody.Cert80
