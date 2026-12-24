module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part04

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp5 : SUpto Ltp ttp Btp 2 12 :=
  SUpto.step utp4 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
