module

public import problems.reduced_body_max_area.lean.certificates.Cert66.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert66
open Pack
theorem up3 : Upto Lp tp lp 13 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 14 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 19 :=
  Upto.step up4 (n := 5) (by decide +kernel)

end ReducedBody.Cert66
