module

public import problems.reduced_body_max_area.lean.certificates.Cert54.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert54
open Pack
theorem up3 : Upto Lp tp lp 11 :=
  Upto.step up2 (n := 7) (by decide +kernel)
theorem up4 : Upto Lp tp lp 16 :=
  Upto.step up3 (n := 5) (by decide +kernel)
theorem up5 : Upto Lp tp lp 23 :=
  Upto.step up4 (n := 7) (by decide +kernel)

end ReducedBody.Cert54
