module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part11

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm5 : SUpto Ltm ttm Btm 2 12 :=
  SUpto.step utm4 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
