module

public import problems.reduced_body_max_area.lean.certificates.Cert44.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert44
open Pack
theorem ur0 : Upto Lr tr lr 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)

end ReducedBody.Cert44
