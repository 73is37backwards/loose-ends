module

public import problems.reduced_body_max_area.lean.certificates.Cert69.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert69
open Pack
theorem up3 : Upto Lp tp lp 8 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 9 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 10 :=
  Upto.step up4 (n := 1) (by decide +kernel)

end ReducedBody.Cert69
