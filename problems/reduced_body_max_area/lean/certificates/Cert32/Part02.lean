module

public import problems.reduced_body_max_area.lean.certificates.Cert32.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert32
open Pack
theorem up6 : Upto Lp tp lp 16 :=
  Upto.step up5 (n := 4) (by decide +kernel)
theorem um0 : Upto Lm tm lm 15 :=
  Upto.step Upto.zero (n := 15) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 5 :=
  Upto.step Upto.zero (n := 5) (by decide +kernel)

end ReducedBody.Cert32
