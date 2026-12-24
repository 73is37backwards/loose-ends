module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert86
open Pack
theorem um6 : Upto Lm tm lm 71 :=
  Upto.step um5 (n := 40) (by decide +kernel)
theorem um7 : Upto Lm tm lm 78 :=
  Upto.step um6 (n := 7) (by decide +kernel)
theorem ur0 : Upto Lr tr lr 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)

end ReducedBody.Cert86
