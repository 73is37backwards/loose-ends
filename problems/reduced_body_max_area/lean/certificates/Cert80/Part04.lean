module

public import problems.reduced_body_max_area.lean.certificates.Cert80.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert80
open Pack
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 11 :=
  Upto.step us0 (n := 5) (by decide +kernel)

end ReducedBody.Cert80
