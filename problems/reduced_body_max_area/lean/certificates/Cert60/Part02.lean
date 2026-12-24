module

public import problems.reduced_body_max_area.lean.certificates.Cert60.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert60
open Pack
theorem up6 : Upto Lp tp lp 31 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 33 :=
  Upto.step up6 (n := 2) (by decide +kernel)
theorem up8 : Upto Lp tp lp 37 :=
  Upto.step up7 (n := 4) (by decide +kernel)

end ReducedBody.Cert60
