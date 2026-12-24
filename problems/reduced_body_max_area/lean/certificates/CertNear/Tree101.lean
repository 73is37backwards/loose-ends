module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Tree100

@[expose] public section

/-! Kernel-checked parts of the eight-box certificate. -/

namespace ReducedBody.CertNear
open Pack
theorem tree101 : chk Lg pg cg (tr.getD 5 .pos) ⟨4, 4, 1, 6, 1, 1, 1, 1, 1⟩ = true := by decide +kernel

end ReducedBody.CertNear
