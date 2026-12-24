module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part20

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem ukm0 : SUpto Lkm tkm Bkm 15 1 :=
  SUpto.step SUpto.zero (n := 1) (by decide +kernel)

end ReducedBody.CertNear
