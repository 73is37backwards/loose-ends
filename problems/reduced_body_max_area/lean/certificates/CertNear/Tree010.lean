module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Tree001

@[expose] public section

/-! Kernel-checked parts of the eight-box certificate. -/

namespace ReducedBody.CertNear
open Pack
theorem tree010 : chk Lg pg cg (tr.getD 2 .pos) ⟨4, 3, 1, 6, 2, 1, 1, 0, 1⟩ = true := by decide +kernel

end ReducedBody.CertNear
