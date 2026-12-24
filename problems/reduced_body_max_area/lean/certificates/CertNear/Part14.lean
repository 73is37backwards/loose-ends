module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part13

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem ump0 : SUpto Lmp tmp Bmp 3 3 :=
  SUpto.step SUpto.zero (n := 3) (by decide +kernel)

end ReducedBody.CertNear
