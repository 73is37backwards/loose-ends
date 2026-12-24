module

public import problems.reduced_body_max_area.lean.certificates.Cert92.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert92
open Pack
theorem um6 : Upto Lm tm lm 33 :=
  Upto.step um5 (n := 7) (by decide +kernel)
theorem um7 : Upto Lm tm lm 73 :=
  Upto.step um6 (n := 40) (by decide +kernel)
theorem um8 : Upto Lm tm lm 93 :=
  Upto.step um7 (n := 20) (by decide +kernel)

end ReducedBody.Cert92
