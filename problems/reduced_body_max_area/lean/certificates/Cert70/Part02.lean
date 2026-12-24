module

public import problems.reduced_body_max_area.lean.certificates.Cert70.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert70
open Pack
theorem um2 : Upto Lm tm lm 45 :=
  Upto.step um1 (n := 28) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)

end ReducedBody.Cert70
