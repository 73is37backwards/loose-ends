module

public import problems.oriented_distinct_weight_saturation.lean.main

/-! The common doubled-card condition on a tournament parent. -/

@[expose] public section

namespace OrientedBlowup

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- Every deletion of the parent is the prescribed one-twin extension of Q.
Inside the double fibre the parent has one arc, by the parent tournament axiom. -/
def DoubledCard (R : J → J → Prop) (Q : I → I → Prop) (h : I) : Prop :=
  ∀ v : J, ∃ f : {z : J // z ≠ v} → I,
    (∀ i, ((Finset.univ : Finset {z : J // z ≠ v}).filter (fun z => f z = i)).card =
      if i = h then 2 else 1) ∧
    ∀ x y, f x ≠ f y → (R x.val y.val ↔ Q (f x) (f y))

end OrientedBlowup
