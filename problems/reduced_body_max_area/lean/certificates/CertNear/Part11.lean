module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part10

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm4 : SUpto Ltm ttm Btm 2 10 :=
  SUpto.step utm3 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
