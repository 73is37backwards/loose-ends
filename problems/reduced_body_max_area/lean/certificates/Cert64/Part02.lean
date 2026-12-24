module

public import problems.reduced_body_max_area.lean.certificates.Cert64.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert64
open Pack
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 15 :=
  Upto.step um0 (n := 4) (by decide +kernel)
theorem um2 : Upto Lm tm lm 45 :=
  Upto.step um1 (n := 30) (by decide +kernel)

end ReducedBody.Cert64
