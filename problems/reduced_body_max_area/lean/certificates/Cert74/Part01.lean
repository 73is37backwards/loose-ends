module

public import problems.reduced_body_max_area.lean.certificates.Cert74.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert74
open Pack
theorem up3 : Upto Lp tp lp 48 :=
  Upto.step up2 (n := 16) (by decide +kernel)
theorem up4 : Upto Lp tp lp 49 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 50 :=
  Upto.step up4 (n := 1) (by decide +kernel)

end ReducedBody.Cert74
