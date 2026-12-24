module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Part03

@[expose] public section

/-! Consecutive kernel-checked certificate batches. -/

namespace ReducedBody.CertNear
open Pack
theorem utp4 : SUpto Ltp ttp Btp 2 10 :=
  SUpto.step utp3 (n := 2) (by decide +kernel)

end ReducedBody.CertNear
