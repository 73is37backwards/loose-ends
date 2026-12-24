module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert86
open Pack
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 12 :=
  Upto.step um0 (n := 1) (by decide +kernel)
theorem um2 : Upto Lm tm lm 17 :=
  Upto.step um1 (n := 5) (by decide +kernel)

end ReducedBody.Cert86
