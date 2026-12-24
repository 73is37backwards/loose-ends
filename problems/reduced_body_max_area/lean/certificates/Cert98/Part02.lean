module

public import problems.reduced_body_max_area.lean.certificates.Cert98.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert98
open Pack
theorem um2 : Upto Lm tm lm 32 :=
  Upto.step um1 (n := 12) (by decide +kernel)
theorem um3 : Upto Lm tm lm 72 :=
  Upto.step um2 (n := 40) (by decide +kernel)
theorem um4 : Upto Lm tm lm 91 :=
  Upto.step um3 (n := 19) (by decide +kernel)

end ReducedBody.Cert98
