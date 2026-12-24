module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part08

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utm2 : SUpto Ltm ttm Btm 2 6 :=
  SUpto.step utm1 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
