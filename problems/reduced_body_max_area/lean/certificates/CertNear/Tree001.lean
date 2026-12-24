module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Tree000

@[expose] public section

/-! Kernel-checked parts of the eight-box certificate. -/

namespace ReducedBody.CertNear
open Pack
theorem tree001 : chk Lg pg cg (tr.getD 1 .pos) ⟨4, 3, 1, 6, 1, 1, 1, 1, 1⟩ = true := by decide +kernel

end ReducedBody.CertNear
