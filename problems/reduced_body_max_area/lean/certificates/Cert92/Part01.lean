module

public import problems.reduced_body_max_area.lean.certificates.Cert92.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert92
open Pack
theorem up3 : Upto Lp tp lp 17 :=
  Upto.step up2 (n := 5) (by decide +kernel)
theorem up4 : Upto Lp tp lp 57 :=
  Upto.step up3 (n := 40) (by decide +kernel)
theorem up5 : Upto Lp tp lp 91 :=
  Upto.step up4 (n := 34) (by decide +kernel)

end ReducedBody.Cert92
