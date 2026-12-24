module

public import problems.reduced_body_max_area.lean.certificates.Cert66.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert66
open Pack
theorem um1 : Upto Lm tm lm 12 :=
  Upto.step um0 (n := 1) (by decide +kernel)
theorem um2 : Upto Lm tm lm 17 :=
  Upto.step um1 (n := 5) (by decide +kernel)
theorem um3 : Upto Lm tm lm 46 :=
  Upto.step um2 (n := 29) (by decide +kernel)

end ReducedBody.Cert66
