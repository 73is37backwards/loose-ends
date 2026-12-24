module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert86
open Pack
theorem um3 : Upto Lm tm lm 23 :=
  Upto.step um2 (n := 6) (by decide +kernel)
theorem um4 : Upto Lm tm lm 24 :=
  Upto.step um3 (n := 1) (by decide +kernel)
theorem um5 : Upto Lm tm lm 31 :=
  Upto.step um4 (n := 7) (by decide +kernel)

end ReducedBody.Cert86
