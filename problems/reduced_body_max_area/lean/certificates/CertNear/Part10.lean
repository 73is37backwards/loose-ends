module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part09

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm3 : SUpto Ltm ttm Btm 2 8 :=
  SUpto.step utm2 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
