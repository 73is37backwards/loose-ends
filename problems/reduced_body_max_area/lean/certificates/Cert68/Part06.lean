module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part05

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem um2 : Upto Lm tm lm 45 :=
  Upto.step um1 (n := 1) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)

end ReducedBody.Cert68
