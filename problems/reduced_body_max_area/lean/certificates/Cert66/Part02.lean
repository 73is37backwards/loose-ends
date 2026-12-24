module

public import problems.reduced_body_max_area.lean.certificates.Cert66.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert66
open Pack
theorem up6 : Upto Lp tp lp 20 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 42 :=
  Upto.step up6 (n := 22) (by decide +kernel)
theorem up8 : Upto Lp tp lp 43 :=
  Upto.step up7 (n := 1) (by decide +kernel)

end ReducedBody.Cert66
