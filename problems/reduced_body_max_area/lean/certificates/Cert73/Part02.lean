module

public import problems.reduced_body_max_area.lean.certificates.Cert73.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert73
open Pack
theorem um1 : Upto Lm tm lm 51 :=
  Upto.step um0 (n := 40) (by decide +kernel)
theorem um2 : Upto Lm tm lm 55 :=
  Upto.step um1 (n := 4) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)

end ReducedBody.Cert73
