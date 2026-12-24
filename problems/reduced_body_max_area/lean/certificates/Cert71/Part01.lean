module

public import problems.reduced_body_max_area.lean.certificates.Cert71.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert71
open Pack
theorem up3 : Upto Lp tp lp 40 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 41 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 42 :=
  Upto.step up4 (n := 1) (by decide +kernel)

end ReducedBody.Cert71
