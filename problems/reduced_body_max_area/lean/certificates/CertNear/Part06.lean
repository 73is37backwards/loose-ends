module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part05

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp6 : SUpto Ltp ttp Btp 2 13 :=
  SUpto.step utp5 (n := 1) (by decide +kernel)

end ReducedBody.CertNear
