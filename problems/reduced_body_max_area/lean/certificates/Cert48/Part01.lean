module

public import problems.reduced_body_max_area.lean.certificates.Cert48.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert48
open Pack
theorem up3 : Upto Lp tp lp 25 :=
  Upto.step up2 (n := 5) (by decide +kernel)
theorem up4 : Upto Lp tp lp 28 :=
  Upto.step up3 (n := 3) (by decide +kernel)
theorem um0 : Upto Lm tm lm 28 :=
  Upto.step Upto.zero (n := 28) (by decide +kernel)

end ReducedBody.Cert48
