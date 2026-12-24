module

public import problems.reduced_body_max_area.lean.certificates.Cert73.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert73
open Pack
theorem us0 : Upto Ls ts ls 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)

end ReducedBody.Cert73
