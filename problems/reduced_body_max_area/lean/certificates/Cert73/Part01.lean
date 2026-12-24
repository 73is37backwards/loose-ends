module

public import problems.reduced_body_max_area.lean.certificates.Cert73.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert73
open Pack
theorem up3 : Upto Lp tp lp 49 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 55 :=
  Upto.step up3 (n := 6) (by decide +kernel)
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)

end ReducedBody.Cert73
