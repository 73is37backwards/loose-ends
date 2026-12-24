module

public import problems.reduced_body_max_area.lean.certificates.Cert38.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert38
open Pack
theorem up0 : Upto Lp tp lp 21 :=
  Upto.step Upto.zero (n := 21) (by decide +kernel)
theorem um0 : Upto Lm tm lm 21 :=
  Upto.step Upto.zero (n := 21) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)

end ReducedBody.Cert38
