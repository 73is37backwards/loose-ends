module

public import problems.reduced_body_max_area.lean.certificates.Cert68.Part06

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert68
open Pack
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 1) (by decide +kernel)

end ReducedBody.Cert68
