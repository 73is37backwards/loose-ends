module
public import problems.dense_cyclic_sums.lean.SignedLift
public import problems.dense_cyclic_sums.lean.TaggedPieces
public import problems.dense_cyclic_sums.lean.PartnerMaps

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

def liftPartnerVertex (f : G → C) (v : PartnerVertex G) : AbsVertex G C :=
  if v.1=0 then Sum.inl (f v.2) else if v.1=1 then Sum.inr (Sum.inl v.2)
  else Sum.inr (Sum.inr (-v.2))

theorem liftPartnerVertex_tag (f : G → C) (P : AbsPiece G G) :
    (signedPieceVerts P).image (liftPartnerVertex f)=tagPiece (liftSignedPiece f P) := by
  ext v
  rcases v with c|v
  · simp [tagPiece,liftSignedPiece,signedPieceVerts,Finset.image_union,
      Finset.image_image,Function.comp_def,liftPartnerVertex]
  · rcases v with y|z
    · simp [tagPiece,liftSignedPiece,signedPieceVerts,Finset.image_union,
        Finset.image_image,Function.comp_def,liftPartnerVertex]
    · simp [tagPiece,liftSignedPiece,signedPieceVerts,Finset.image_union,
        Finset.image_image,Function.comp_def,liftPartnerVertex]

omit [DecidableEq G] [DecidableEq C] in
theorem liftPartnerVertex_injOn (I : DenseInstance G C) (f : G → C)
    (X : Finset G) (hf : ∀ a ∈ X,I.label (f a)=a) :
    Set.InjOn (liftPartnerVertex f) {v | v.1=0 → v.2∈X} := by
  intro a ha b hb hab
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [liftPartnerVertex] at hab ⊢
  · have H := congrArg I.label hab
    rw [hf x (ha rfl),hf y (hb rfl)] at H
    exact H
  · exact hab
  · exact hab

theorem lift_support_disjoint (I : DenseInstance G C) (f : G → C)
    (X : Finset G) (hf : ∀ a ∈ X,I.label (f a)=a)
    (U V : Finset (PartnerVertex G))
    (hU : ∀ v ∈ U,v.1=0 → v.2∈X)
    (hV : ∀ v ∈ V,v.1=0 → v.2∈X)
    (h : Disjoint U V) :
    Disjoint (U.image (liftPartnerVertex f)) (V.image (liftPartnerVertex f)) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hb
  have he := liftPartnerVertex_injOn I f X hf (hU u hu) (hV v hv) (heu.trans hev.symm)
  exact Finset.disjoint_left.mp h hu (he ▸ hv)

theorem lift_core_perfect (I : DenseInstance G C) (f : G → C)
    (X Y Z : Finset G) (F : Finset (CoreEdge G)) (P : AbsPiece G G)
    (M : Finset (CoreEdge G))
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (hM : CorePerfect X Y Z F P M) :
    PerfectOn I (liftSignedPiece f P) (M.image (liftSignedEdge f)) := by
  apply lift_signed_perfect I f P M hM.1 hM.2.1
  · intro e he
    exact hf _ (hM.2.2 e he).1
  · intro e he
    exact hy (hM.2.2 e he).2.1
  · intro e he
    exact hz (Finset.mem_image_of_mem Neg.neg (hM.2.2 e he).2.2.1)
  · intro e he
    exact (hM.2.2 e he).2.2.2.1

theorem liftSignedPiece_diff (I : DenseInstance G C) (f : G → C)
    (P Q : AbsPiece G G)
    (hP : ∀ a ∈ P.x,I.label (f a)=a)
    (hQ : ∀ a ∈ Q.x,I.label (f a)=a) :
    liftSignedPiece f (P.diff Q) =
      (liftSignedPiece f P).diff (liftSignedPiece f Q) := by
  unfold liftSignedPiece AbsPiece.diff
  congr 1
  · ext c
    simp only [Finset.mem_image,Finset.mem_sdiff]
    constructor
    · rintro ⟨a,⟨ha,hna⟩,rfl⟩
      refine ⟨⟨a,ha,rfl⟩,?_⟩
      rintro ⟨b,hb,hbEq⟩
      have H := congrArg I.label hbEq
      rw [hQ b hb,hP a ha] at H
      exact hna (H ▸ hb)
    · rintro ⟨⟨a,ha,rfl⟩,hna⟩
      exact ⟨a,⟨ha,fun h => hna ⟨a,h,rfl⟩⟩,rfl⟩
  · ext z
    simp only [Finset.mem_image,Finset.mem_sdiff]
    constructor
    · rintro ⟨a,⟨ha,hna⟩,rfl⟩
      refine ⟨⟨a,ha,rfl⟩,?_⟩
      rintro ⟨b,hb,hbEq⟩
      exact hna (neg_injective hbEq ▸ hb)
    · rintro ⟨⟨a,ha,rfl⟩,hna⟩
      exact ⟨a,⟨ha,fun h => hna ⟨a,h,rfl⟩⟩,rfl⟩

end DenseCyclicSums
