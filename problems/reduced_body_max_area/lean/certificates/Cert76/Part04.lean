module

public import problems.reduced_body_max_area.lean.certificates.Cert76.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.Cert76
open Pack
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 10 :=
  Upto.step us0 (n := 4) (by decide +kernel)

end ReducedBody.Cert76
