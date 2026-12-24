module

public import problems.reduced_body_max_area.lean.certificates.Cert69.Part05

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert69
open Pack
theorem us0 : Upto Ls ts ls 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)

end ReducedBody.Cert69
