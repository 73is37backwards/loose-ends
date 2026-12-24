module

public import problems.reduced_body_max_area.lean.certificates.Cert56.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert56
open Pack
theorem up3 : Upto Lp tp lp 23 :=
  Upto.step up2 (n := 5) (by decide +kernel)
theorem up4 : Upto Lp tp lp 24 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 30 :=
  Upto.step up4 (n := 6) (by decide +kernel)

end ReducedBody.Cert56
