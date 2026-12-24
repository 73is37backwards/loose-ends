module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part16

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem umm1 : SUpto Lmm tmm Bmm 3 5 :=
  SUpto.step umm0 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
