module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part00

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp1 : SUpto Ltp ttp Btp 2 4 :=
  SUpto.step utp0 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
