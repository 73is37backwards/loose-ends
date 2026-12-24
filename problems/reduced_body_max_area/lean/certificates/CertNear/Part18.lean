module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part17

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem uhp0 : SUpto Lhp thp Bhp 13 2 :=
  SUpto.step SUpto.zero (n := 2) (by decide +kernel)

end ReducedBody.CertNear
