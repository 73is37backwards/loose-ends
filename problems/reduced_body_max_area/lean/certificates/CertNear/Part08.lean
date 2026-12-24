module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part07

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm1 : SUpto Ltm ttm Btm 2 4 :=
  SUpto.step utm0 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
