module
public import problems.dense_cyclic_sums.lean.PartnerLift
public import problems.dense_cyclic_sums.lean.CoreLocalReplacement
public import problems.dense_cyclic_sums.lean.PartnerMatching

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq C]

omit [Fintype G] in
/-- Lift the two local matching alternatives with different representatives
only at an external X label.  Equality of the physical helper piece is the
exact requirement: the external vertex and an old replacement vertex may
have identical labels but different occurrence identities. -/
theorem lift_local_replacement (I : DenseInstance G C)
    (X Y Z : Finset G) (F : Finset (CoreEdge G)) (B E O : AbsPiece G G)
    (L : CoreLocalReplacement X Y Z F B E O)
    (f g : G → C)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hg : ∀ a ∈ X,g a∈I.X ∧ I.label (g a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (hH : liftSignedPiece g L.helper=liftSignedPiece f L.helper) :
    (∃ M, PerfectOn I ((liftSignedPiece f L.helper).cup (liftSignedPiece g E)) M) ∧
    (∃ M, PerfectOn I ((liftSignedPiece f L.helper).cup (liftSignedPiece f O)) M) := by
  obtain ⟨M,hM⟩ := L.before
  obtain ⟨N,hN⟩ := L.after
  refine ⟨⟨M.image (liftSignedEdge g),?_⟩,⟨N.image (liftSignedEdge f),?_⟩⟩
  · have H := lift_core_perfect I g X Y Z F _ M hg hy hz hM
    rwa [liftSignedPiece_cup,hH] at H
  · have H := lift_core_perfect I f X Y Z F _ N hf hy hz hN
    rwa [liftSignedPiece_cup] at H

omit [Fintype G] in
/-- Extending both helper states with the same partner matching is sound,
with disjointness checked against each full physical state. -/
theorem extend_two_matching_states (I : DenseInstance G C)
    (H E O P : AbsPiece G C)
    (hb : ∃ M, PerfectOn I (H.cup E) M)
    (ha : ∃ M, PerfectOn I (H.cup O) M)
    (hp : ∃ M, PerfectOn I P M)
    (hBE : (H.cup E).disj P)
    (hAO : (H.cup O).disj P) :
    (∃ M, PerfectOn I ((H.cup P).cup E) M) ∧
    (∃ M, PerfectOn I ((H.cup P).cup O) M) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨N,hN⟩ := ha
  obtain ⟨Q,hQ⟩ := hp
  refine ⟨⟨M∪Q,?_⟩,⟨N∪Q,?_⟩⟩
  · have B := perfect_union_disj hM hQ hBE
    simpa [AbsPiece.cup,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using B
  · have B := perfect_union_disj hN hQ hAO
    simpa [AbsPiece.cup,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using B

omit [Fintype G] [AddCommGroup G] in
theorem piece_cup_diff_cancel {H O : AbsPiece G C} (h : H.disj O) :
    (H.cup O).diff O=H := by
  rcases H with ⟨hx,hy,hz⟩
  rcases O with ⟨ox,oy,oz⟩
  rcases h with ⟨h1,h2,h3⟩
  simp only [AbsPiece.cup,AbsPiece.diff]
  congr 1 <;> ext x <;> simp only [Finset.mem_sdiff,Finset.mem_union] <;>
    first | exact ⟨fun h=>h.1.resolve_right h.2,fun h=>⟨Or.inl h,fun hh=>Finset.disjoint_left.mp h1 h hh⟩⟩
          | exact ⟨fun h=>h.1.resolve_right h.2,fun h=>⟨Or.inl h,fun hh=>Finset.disjoint_left.mp h2 h hh⟩⟩
          | exact ⟨fun h=>h.1.resolve_right h.2,fun h=>⟨Or.inl h,fun hh=>Finset.disjoint_left.mp h3 h hh⟩⟩

omit [Fintype G] in
theorem local_active_states (I : DenseInstance G C)
    (H E O : AbsPiece G C)
    (hO : H.disj O)
    (hb : ∃ M, PerfectOn I (H.cup E) M)
    (ha : ∃ M, PerfectOn I (H.cup O) M) :
    (∃ M, PerfectOn I (H.cup O) M) ∧
    (∃ M, PerfectOn I (((H.cup O).diff O).cup E) M) :=
  ⟨ha,by rwa [piece_cup_diff_cancel hO]⟩

end DenseCyclicSums
