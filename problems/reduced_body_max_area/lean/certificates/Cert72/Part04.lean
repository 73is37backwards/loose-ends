module

public import problems.reduced_body_max_area.lean.certificates.Cert72.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert72
open Pack
theorem us1 : Upto Ls ts ls 10 :=
  Upto.step us0 (n := 4) (by decide +kernel)

end ReducedBody.Cert72
