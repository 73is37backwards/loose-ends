module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem up9 : Upto Lp tp lp 45 :=
  Upto.step up8 (n := 23) (by decide +kernel)
theorem up10 : Upto Lp tp lp 46 :=
  Upto.step up9 (n := 1) (by decide +kernel)
theorem up11 : Upto Lp tp lp 47 :=
  Upto.step up10 (n := 1) (by decide +kernel)

end ReducedBody.Cert68
