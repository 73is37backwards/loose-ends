module

public import problems.reduced_body_max_area.lean.certificates.Cert98.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert98
open Pack
theorem ur0 : Upto Lr tr lr 13 :=
  Upto.step Upto.zero (n := 13) (by decide +kernel)
theorem us0 : Upto Ls ts ls 13 :=
  Upto.step Upto.zero (n := 13) (by decide +kernel)

end ReducedBody.Cert98
