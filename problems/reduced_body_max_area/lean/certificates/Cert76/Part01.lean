module

public import problems.reduced_body_max_area.lean.certificates.Cert76.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert76
open Pack
theorem up3 : Upto Lp tp lp 36 :=
  Upto.step up2 (n := 4) (by decide +kernel)
theorem up4 : Upto Lp tp lp 41 :=
  Upto.step up3 (n := 5) (by decide +kernel)
theorem up5 : Upto Lp tp lp 43 :=
  Upto.step up4 (n := 2) (by decide +kernel)

end ReducedBody.Cert76
