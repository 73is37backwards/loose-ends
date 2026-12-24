module

public import problems.reduced_body_max_area.lean.certificates.Cert69.Part04

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert69
open Pack
theorem um2 : Upto Lm tm lm 16 :=
  Upto.step um1 (n := 5) (by decide +kernel)
theorem um3 : Upto Lm tm lm 45 :=
  Upto.step um2 (n := 29) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)

end ReducedBody.Cert69
