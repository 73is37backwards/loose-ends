module

public import problems.reduced_body_max_area.lean.certificates.Cert50.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert50
open Pack
theorem ur0 : Upto Lr tr lr 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)

end ReducedBody.Cert50
