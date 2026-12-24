module

public import problems.reduced_body_max_area.lean.certificates.Cert71.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert71
open Pack
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 3) (by decide +kernel)

end ReducedBody.Cert71
