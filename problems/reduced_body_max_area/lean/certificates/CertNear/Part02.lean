module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part01

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp2 : SUpto Ltp ttp Btp 2 6 :=
  SUpto.step utp1 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
