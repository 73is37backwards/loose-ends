module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part15

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem umm0 : SUpto Lmm tmm Bmm 3 3 :=
  SUpto.step SUpto.zero (n := 3) (by decide +kernel)

end ReducedBody.CertNear
