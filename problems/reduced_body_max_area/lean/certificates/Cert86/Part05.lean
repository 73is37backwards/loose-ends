module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Part04

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert86
open Pack
theorem us0 : Upto Ls ts ls 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)

end ReducedBody.Cert86
