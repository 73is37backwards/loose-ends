module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert86
open Pack
theorem up3 : Upto Lp tp lp 31 :=
  Upto.step up2 (n := 8) (by decide +kernel)
theorem up4 : Upto Lp tp lp 71 :=
  Upto.step up3 (n := 40) (by decide +kernel)
theorem up5 : Upto Lp tp lp 78 :=
  Upto.step up4 (n := 7) (by decide +kernel)

end ReducedBody.Cert86
