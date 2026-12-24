module

public import problems.reduced_body_max_area.lean.certificates.Cert66.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert66
open Pack
theorem up9 : Upto Lp tp lp 45 :=
  Upto.step up8 (n := 2) (by decide +kernel)
theorem up10 : Upto Lp tp lp 48 :=
  Upto.step up9 (n := 3) (by decide +kernel)
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)

end ReducedBody.Cert66
