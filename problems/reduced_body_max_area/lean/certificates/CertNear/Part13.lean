module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part12

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm6 : SUpto Ltm ttm Btm 2 13 :=
  SUpto.step utm5 (n := 1) (by decide +kernel)

end ReducedBody.CertNear
