module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Tree111

@[expose] public section

/-! Kernel-checked parts of the eight-box certificate. -/

namespace ReducedBody.CertNear
open Pack
theorem treeAll : chk8 Lg pg cg tr = true := by
  simp only [chk8, allN, Nat.reduceAdd, Nat.reduceMul, tree000, tree001, tree010, tree011, tree100, tree101, tree110, tree111, Bool.and_true]

end ReducedBody.CertNear
