module

public import problems.reduced_body_max_area.lean.certificates.Cert74.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert74
open Pack
theorem um2 : Upto Lm tm lm 55 :=
  Upto.step um1 (n := 38) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
theorem us0 : Upto Ls ts ls 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)

end ReducedBody.Cert74
