module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part02

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp3 : SUpto Ltp ttp Btp 2 8 :=
  SUpto.step utp2 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
