module

public import problems.reduced_body_max_area.lean.certificates.Cert32.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert32
open Pack
theorem us0 : Upto Ls ts ls 5 :=
  Upto.step Upto.zero (n := 5) (by decide +kernel)

end ReducedBody.Cert32
