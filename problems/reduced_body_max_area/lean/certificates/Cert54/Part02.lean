module

public import problems.reduced_body_max_area.lean.certificates.Cert54.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert54
open Pack
theorem up6 : Upto Lp tp lp 24 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 28 :=
  Upto.step up6 (n := 4) (by decide +kernel)
theorem um0 : Upto Lm tm lm 28 :=
  Upto.step Upto.zero (n := 28) (by decide +kernel)

end ReducedBody.Cert54
