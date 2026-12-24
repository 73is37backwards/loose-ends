module

public import problems.reduced_body_max_area.lean.certificates.Cert60.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert60
open Pack
theorem us1 : Upto Ls ts ls 8 :=
  Upto.step us0 (n := 1) (by decide +kernel)

end ReducedBody.Cert60
