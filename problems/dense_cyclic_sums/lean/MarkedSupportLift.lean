module
public import problems.dense_cyclic_sums.lean.PartnerMatching
public import problems.dense_cyclic_sums.lean.PartnerLift

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

theorem core_perfect_piece_subset {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {P : AbsPiece G G} {M : Finset (CoreEdge G)}
    (h : CorePerfect X Y Z F P M) : P.sub ⟨X,Y,Z⟩ := by
  rw [← h.2.1]
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (h.2.2 e he).1
  constructor
  · intro y hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
    exact (h.2.2 e he).2.1
  · intro z hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    exact (h.2.2 e he).2.2.1

omit [AddCommGroup G] in
theorem signedPieceVerts_sub {P Q : AbsPiece G G} (h : P.sub Q) :
    signedPieceVerts P⊆signedPieceVerts Q := by
  intro v hv
  rw [mem_signedPieceVerts] at hv ⊢
  rcases hv with ⟨h0,hp⟩|⟨h1,hp⟩|⟨h2,hp⟩
  · exact Or.inl ⟨h0,h.1 hp⟩
  · exact Or.inr (Or.inl ⟨h1,h.2.1 hp⟩)
  · exact Or.inr (Or.inr ⟨h2,h.2.2 hp⟩)

omit [AddCommGroup G] in
theorem signedPieceVerts_cup (P Q : AbsPiece G G) :
    signedPieceVerts (P.cup Q)=signedPieceVerts P∪signedPieceVerts Q := by
  ext v
  simp only [mem_signedPieceVerts,Finset.mem_union,AbsPiece.cup]
  tauto

theorem marked_lift_support {ell : ℕ} (I : DenseInstance G C)
    (X Y Z : Finset G) (f : G → C) (param : Fin ell → G×G) (ε : ℝ)
    (F : Finset (CoreEdge G)) (M : Finset (CoreEdge G)) (R S : AbsPiece G G)
    (idx : CoreEdge G → Fin ell) (A : LocalMark (PartnerVertex G) (Fin ell))
    (hM : CorePerfect X Y Z F R M)
    (hE : PartnerEnlarged (indexedPartnerPerm param) signedEdgeVerts M
      (signedPieceVerts R) (signedPieceVerts S) (partnerGoodIndices X Y Z param ε) idx A)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    let P := signedVertsPiece (partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx)
    (liftSignedPiece f P).disj (liftSignedPiece f R) ∧
    P.disj S ∧
    (∃ N,PerfectOn I (liftSignedPiece f P) N) ∧
    tagPiece ((liftSignedPiece f R).cup (liftSignedPiece f P)) =
      A.vertices.image (liftPartnerVertex f) ∧
    A.vertices⊆signedPieceVerts ⟨X,Y,Z⟩ := by
  dsimp only
  let P := signedVertsPiece (partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx)
  have hP := chosenPartnerMatching_perfect hE
  have hpSub := core_perfect_piece_subset hP
  have hrSub := core_perfect_piece_subset hM
  have hD : P.disj R := by
    apply (signedPieceVerts_disj P R).1
    rw [show signedPieceVerts P = partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx from signedVertsPiece_inverse _]
    exact Finset.disjoint_of_subset_right Finset.subset_union_left hE.2.2.1
  have hDS : P.disj S := by
    apply (signedPieceVerts_disj P S).1
    rw [show signedPieceVerts P = partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx from signedVertsPiece_inverse _]
    exact Finset.disjoint_of_subset_right Finset.subset_union_right hE.2.2.1
  have hPmatch := lift_core_perfect I f X Y Z ∅ _ _ hf hy hz hP
  refine ⟨liftSignedPiece_disjoint I f hD (fun x hx=>(hf x (hpSub.1 hx)).2)
    (fun x hx=>(hf x (hrSub.1 hx)).2),hDS,⟨_,hPmatch⟩,?_,?_⟩
  · rw [← liftSignedPiece_cup,←liftPartnerVertex_tag,signedPieceVerts_cup]
    rw [show signedPieceVerts P=partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx from signedVertsPiece_inverse _]
    rw [hE.2.2.2.1]
  · rw [hE.2.2.2.1,←show signedPieceVerts P=partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts M idx from signedVertsPiece_inverse _]
    exact Finset.union_subset (signedPieceVerts_sub hrSub) (signedPieceVerts_sub hpSub)

end DenseCyclicSums
