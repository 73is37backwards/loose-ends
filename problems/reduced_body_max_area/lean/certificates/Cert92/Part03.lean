module

public import problems.reduced_body_max_area.lean.certificates.Cert92.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert92
open Pack
theorem um3 : Upto Lm tm lm 18 :=
  Upto.step um2 (n := 1) (by decide +kernel)
theorem um4 : Upto Lm tm lm 25 :=
  Upto.step um3 (n := 7) (by decide +kernel)
theorem um5 : Upto Lm tm lm 26 :=
  Upto.step um4 (n := 1) (by decide +kernel)

end ReducedBody.Cert92
