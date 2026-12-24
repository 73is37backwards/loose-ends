module

public import problems.reduced_body_max_area.lean.certificates.Cert38.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert38
open Pack
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)

end ReducedBody.Cert38
