module

public import problems.reduced_body_max_area.lean.certificates.Cert72.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert72
open Pack
theorem um1 : Upto Lm tm lm 55 :=
  Upto.step um0 (n := 15) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)

end ReducedBody.Cert72
