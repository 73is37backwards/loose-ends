module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Tree110

@[expose] public section

/-! Kernel-checked parts of the eight-box certificate. -/

namespace ReducedBody.CertNear
open Pack
theorem tree111 : chk Lg pg cg (tr.getD 7 .pos) ⟨4, 4, 1, 6, 2, 1, 1, 1, 1⟩ = true := by decide +kernel

end ReducedBody.CertNear
