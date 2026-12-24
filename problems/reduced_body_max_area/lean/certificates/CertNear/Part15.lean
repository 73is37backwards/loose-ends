module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part14

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem ump1 : SUpto Lmp tmp Bmp 3 5 :=
  SUpto.step ump0 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
