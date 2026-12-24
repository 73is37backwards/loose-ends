module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem up6 : Upto Lp tp lp 16 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 17 :=
  Upto.step up6 (n := 1) (by decide +kernel)
theorem up8 : Upto Lp tp lp 22 :=
  Upto.step up7 (n := 5) (by decide +kernel)

end ReducedBody.Cert68
