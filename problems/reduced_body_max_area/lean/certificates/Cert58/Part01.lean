module

public import problems.reduced_body_max_area.lean.certificates.Cert58.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert58
open Pack
theorem up3 : Upto Lp tp lp 14 :=
  Upto.step up2 (n := 3) (by decide +kernel)
theorem up4 : Upto Lp tp lp 18 :=
  Upto.step up3 (n := 4) (by decide +kernel)
theorem up5 : Upto Lp tp lp 30 :=
  Upto.step up4 (n := 12) (by decide +kernel)

end ReducedBody.Cert58
