module
public import problems.dense_cyclic_sums.lean.FormalFormAdapter
public import problems.dense_cyclic_sums.lean.LocalFormLift
public import problems.dense_cyclic_sums.lean.TwoPhaseAbsorption

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C A : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C] [DecidableEq A]

theorem liftSignedPiece_union (f : G → C) (s : Finset A) (P : A → AbsPiece G G) :
    liftSignedPiece f (pieceUnion s P)=pieceUnion s (fun i => liftSignedPiece f (P i)) := by
  induction s using Finset.induction_on with
  | empty => simp [liftSignedPiece,AbsPiece.empty]
  | insert i s hi ih => simp only [pieceUnion_insert,liftSignedPiece_cup,ih]

theorem lift_active_replacement {m : ℕ} (f : G → C) (p : FormalHelper m → AbsPiece G G)
    (j : FormalActive m) :
    activeReplacement (fun h => liftSignedPiece f (p h)) j =
      liftSignedPiece f (activeReplacement p j) := by
  simp [activeReplacement,fiberPiece,liftSignedPiece_union]

theorem lift_base_replacement {m : ℕ} (f : G → C) (p : FormalHelper m → AbsPiece G G)
    (j : Fin m×Bool) :
    baseReplacement (fun h => liftSignedPiece f (p h)) j =
      liftSignedPiece f (baseReplacement p j) := by
  simp [baseReplacement,fiberPiece,liftSignedPiece_union]

theorem lift_core_disjoint_reverse (f : G → C)
    (P Q : AbsPiece G G) (h : (liftSignedPiece f P).disj (liftSignedPiece f Q)) :
    P.disj Q := by
  refine ⟨?_,h.2.1,?_⟩
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp h.1 (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb)
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp h.2.2 (Finset.mem_image_of_mem Neg.neg ha) (Finset.mem_image_of_mem Neg.neg hb)

end DenseCyclicSums
