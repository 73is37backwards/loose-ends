module

public import problems.reduced_body_max_area.lean.certificates.Cert70.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert70
open Pack
theorem up3 : Upto Lp tp lp 45 :=
  Upto.step up2 (n := 28) (by decide +kernel)
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 17 :=
  Upto.step um0 (n := 6) (by decide +kernel)

end ReducedBody.Cert70
