module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part18

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem uhm0 : SUpto Lhm thm Bhm 13 2 :=
  SUpto.step SUpto.zero (n := 2) (by decide +kernel)

end ReducedBody.CertNear
