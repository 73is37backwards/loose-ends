module

public import problems.reduced_body_max_area.lean.certificates.Cert69.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert69
open Pack
theorem up9 : Upto Lp tp lp 17 :=
  Upto.step up8 (n := 1) (by decide +kernel)
theorem up10 : Upto Lp tp lp 18 :=
  Upto.step up9 (n := 1) (by decide +kernel)
theorem up11 : Upto Lp tp lp 23 :=
  Upto.step up10 (n := 5) (by decide +kernel)

end ReducedBody.Cert69
