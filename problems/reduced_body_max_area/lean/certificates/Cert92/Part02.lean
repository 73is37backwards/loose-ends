module

public import problems.reduced_body_max_area.lean.certificates.Cert92.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert92
open Pack
theorem um0 : Upto Lm tm lm 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem um1 : Upto Lm tm lm 12 :=
  Upto.step um0 (n := 5) (by decide +kernel)
theorem um2 : Upto Lm tm lm 17 :=
  Upto.step um1 (n := 5) (by decide +kernel)

end ReducedBody.Cert92
