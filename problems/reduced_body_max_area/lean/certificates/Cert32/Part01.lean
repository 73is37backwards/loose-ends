module

public import problems.reduced_body_max_area.lean.certificates.Cert32.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert32
open Pack
theorem up3 : Upto Lp tp lp 10 :=
  Upto.step up2 (n := 7) (by decide +kernel)
theorem up4 : Upto Lp tp lp 11 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 12 :=
  Upto.step up4 (n := 1) (by decide +kernel)

end ReducedBody.Cert32
