module

public import problems.reduced_body_max_area.lean.certificates.Cert80.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert80
open Pack
theorem um2 : Upto Lm tm lm 63 :=
  Upto.step um1 (n := 40) (by decide +kernel)
theorem um3 : Upto Lm tm lm 66 :=
  Upto.step um2 (n := 3) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)

end ReducedBody.Cert80
