module

public import problems.reduced_body_max_area.lean.certificates.Cert56.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert56
open Pack
theorem um1 : Upto Lm tm lm 36 :=
  Upto.step um0 (n := 31) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)

end ReducedBody.Cert56
