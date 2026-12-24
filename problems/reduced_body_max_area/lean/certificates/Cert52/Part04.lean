module

public import problems.reduced_body_max_area.lean.certificates.Cert52.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert52
open Pack
theorem um0 : Upto Lm tm lm 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem um1 : Upto Lm tm lm 9 :=
  Upto.step um0 (n := 6) (by decide +kernel)
theorem um2 : Upto Lm tm lm 28 :=
  Upto.step um1 (n := 19) (by decide +kernel)

end ReducedBody.Cert52
