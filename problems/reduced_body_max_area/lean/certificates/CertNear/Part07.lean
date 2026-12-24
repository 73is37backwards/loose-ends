module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part06

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm0 : SUpto Ltm ttm Btm 2 2 :=
  SUpto.step SUpto.zero (n := 2) (by decide +kernel)

end ReducedBody.CertNear
