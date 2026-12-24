module

public import problems.reduced_body_max_area.lean.certificates.Cert98.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert98
open Pack
theorem up3 : Upto Lp tp lp 91 :=
  Upto.step up2 (n := 27) (by decide +kernel)
theorem um0 : Upto Lm tm lm 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem um1 : Upto Lm tm lm 20 :=
  Upto.step um0 (n := 13) (by decide +kernel)

end ReducedBody.Cert98
