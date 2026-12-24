module

public import problems.reduced_body_max_area.lean.certificates.Cert52.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert52
open Pack
theorem up9 : Upto Lp tp lp 21 :=
  Upto.step up8 (n := 1) (by decide +kernel)
theorem up10 : Upto Lp tp lp 23 :=
  Upto.step up9 (n := 2) (by decide +kernel)
theorem up11 : Upto Lp tp lp 33 :=
  Upto.step up10 (n := 10) (by decide +kernel)

end ReducedBody.Cert52
