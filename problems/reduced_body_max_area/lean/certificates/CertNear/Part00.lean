module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Data

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp0 : SUpto Ltp ttp Btp 2 2 :=
  SUpto.step SUpto.zero (n := 2) (by decide +kernel)

end ReducedBody.CertNear
