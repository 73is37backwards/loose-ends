module

public import problems.reduced_body_max_area.lean.certificates.Cert76.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert76
open Pack
theorem up6 : Upto Lp tp lp 50 :=
  Upto.step up5 (n := 7) (by decide +kernel)
theorem up7 : Upto Lp tp lp 51 :=
  Upto.step up6 (n := 1) (by decide +kernel)
theorem up8 : Upto Lp tp lp 57 :=
  Upto.step up7 (n := 6) (by decide +kernel)

end ReducedBody.Cert76
