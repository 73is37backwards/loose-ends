module

public import problems.reduced_body_max_area.lean.certificates.Cert70.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert70
open Pack
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 2) (by decide +kernel)

end ReducedBody.Cert70
