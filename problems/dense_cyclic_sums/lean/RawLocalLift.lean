module
public import problems.dense_cyclic_sums.lean.CoreCandidates
public import problems.dense_cyclic_sums.lean.FormalLiftAdapter
public import problems.dense_cyclic_sums.lean.TemplateBudget
public import problems.dense_cyclic_sums.lean.PartnerTriple

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [DecidableEq C]

omit [Fintype G] in
theorem corePerfect_sub_core {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {P : AbsPiece G G} {M : Finset (CoreEdge G)} (hM : CorePerfect X Y Z F P M) :
    P.sub ⟨X,Y,Z⟩ := by
  rw [←hM.2.1]
  refine ⟨?_,?_,?_⟩ <;> intro a ha <;>
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  · exact (hM.2.2 _ he).1
  · exact (hM.2.2 _ he).2.1
  · exact (hM.2.2 _ he).2.2.1

omit [Fintype G] in
theorem coreHasPerfect_sub_core {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {P : AbsPiece G G} (hP : CoreHasPerfect X Y Z F P) :
    P.sub ⟨X,Y,Z⟩ := by
  obtain ⟨M,hM⟩ := hP
  exact corePerfect_sub_core hM

omit [Fintype G] in
theorem coreHasPerfect_equal_cards {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {P : AbsPiece G G} (hP : CoreHasPerfect X Y Z F P) :
    P.x.card=P.y.card ∧ P.x.card=P.z.card := by
  obtain ⟨M,hM⟩ := hP
  rw [←hM.2.1]
  exact ⟨hM.1.card_coveredX.trans hM.1.card_coveredY.symm,
    hM.1.card_coveredX.trans hM.1.card_coveredZ.symm⟩

omit [Fintype G] in
/-- Even when only the two actual matching states are exposed, the helper
cannot contain its external X label: balancing the occupied state and the
external state forces one extra X vertex in the latter. -/
theorem coreActive_external_X_avoided {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A : CoreActiveForm X Y Z} (W : CoreActiveCandidate F A) (hm : A.mode=1) :
    A.a∉W.helper.x := by
  have hbase := coreHasPerfect_equal_cards W.perfect
  have halt := coreHasPerfect_equal_cards W.alternate
  have hold := W.disjOlds
  have hXY := W.dyz
  have hO : W.olds=⟨{-W.v0-A.b,W.w0},{-W.w0-A.c},{W.v0}⟩ := by
    simp [CoreActiveCandidate.olds,signedOlds,signedOldX,signedOldY,signedOldZ,hm,
      corePair,xyPair,AbsPiece.cup,AbsPiece.empty]
  have hne : -W.v0-A.b≠W.w0 := by
    have H := hXY.1
    simp [signedOldY,signedOldZ,hm,corePair,xyPair] at H
    exact H
  have hold' : W.helper.disj W.olds := hold
  have hx : (W.helper.cup W.olds).x.card=W.helper.x.card+2 := by
    change (W.helper.x∪W.olds.x).card=_
    rw [Finset.card_union_of_disjoint hold'.1,hO]
    simp [hne]
  have hy : (W.helper.cup W.olds).y.card=W.helper.y.card+1 := by
    change (W.helper.y∪W.olds.y).card=_
    rw [Finset.card_union_of_disjoint hold'.2.1,hO]
    simp
  change (W.helper.cup W.olds).x.card=(W.helper.cup W.olds).y.card ∧ _ at hbase
  have hbase' : W.helper.x.card+2=W.helper.y.card+1 := hx.symm.trans (hbase.1.trans hy)
  by_contra ha
  have hh : W.helper.cup A.external=W.helper := by
    apply absPiece_ext
    · simp [CoreActiveForm.external,signedExternal,hm,xExternal,AbsPiece.cup,ha]
    · simp [CoreActiveForm.external,signedExternal,hm,xExternal,AbsPiece.cup]
    · simp [CoreActiveForm.external,signedExternal,hm,xExternal,AbsPiece.cup]
  rw [hh] at halt
  omega

omit [Fintype G] in
/-- Lift an active signed candidate to its actual two matching states,
overriding only the one genuine external occurrence. -/
theorem lift_raw_active_candidate (I : DenseInstance G C)
    (X Y Z : Finset G) (F : Finset (CoreEdge G))
    (A : CoreActiveForm X Y Z) (W : CoreActiveCandidate F A)
    (f : G→C) (x : C)
    (hf : ∀ a∈X,f a∈I.X ∧ I.label (f a)=a)
    (hx : A.mode=1→x∈I.X ∧ I.label x=A.a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    let H := liftSignedPiece f W.helper
    let O := liftSignedPiece f W.olds
    let E := physicalExternal A.mode x A.b A.c
    H.disj O ∧
    (∃ M, PerfectOn I (H.cup O) M) ∧
    ∃ M, PerfectOn I (((H.cup O).diff O).cup E) M := by
  dsimp only
  have hp := coreHasPerfect_sub_core W.perfect
  change (W.helper.cup W.olds).sub ⟨X,Y,Z⟩ at hp
  have hH : W.helper.sub ⟨X,Y,Z⟩ := AbsPiece.sub_trans (AbsPiece.cup_sub_left _ _) hp
  have hO : W.olds.sub ⟨X,Y,Z⟩ := AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) hp
  have hd := liftSignedPiece_disjoint I f W.disjOlds
    (fun a ha => (hf a (hH.1 ha)).2) (fun a ha => (hf a (hO.1 ha)).2)
  obtain ⟨M,hM⟩ := W.perfect
  obtain ⟨N,hN⟩ := W.alternate
  let g := localRepresentative A.mode f A.a x
  have hg := localRepresentative_valid I A.mode f A.a x X hf hx
  have hN' := lift_core_perfect I g X Y Z F _ N hg hy hz hN
  have hH_eq : liftSignedPiece g W.helper=liftSignedPiece f W.helper :=
    localRepresentative_piece A.mode f A.a x W.helper (coreActive_external_X_avoided W)
  have hN'' : PerfectOn I ((liftSignedPiece f W.helper).cup
      (physicalExternal A.mode x A.b A.c)) (N.image (liftSignedEdge g)) := by
    rw [liftSignedPiece_cup,hH_eq] at hN'
    simpa [CoreActiveForm.external,g,localRepresentative_external] using hN'
  have hM' := lift_core_perfect I f X Y Z F _ M hf hy hz hM
  rw [liftSignedPiece_cup] at hM'
  refine ⟨hd,⟨_,hM'⟩,?_⟩
  change (liftSignedPiece f W.helper).disj (liftSignedPiece f W.olds) at hd
  rw [piece_cup_diff_cancel hd]
  exact ⟨_,hN''⟩

omit [Fintype G] in
theorem lift_raw_base_candidate (I : DenseInstance G C)
    (X Y Z : Finset G) (F : Finset (CoreEdge G))
    (A : CoreBaseForm X Y Z) (W : CoreBaseCandidate F A)
    (f : G→C) (hf : ∀ a∈X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    (∃ M, PerfectOn I (liftSignedPiece f W.helper) M) ∧
    ∃ M, PerfectOn I ((liftSignedPiece f W.helper).cup (liftSignedPiece f A.olds)) M := by
  obtain ⟨M,hM⟩ := W.perfect
  obtain ⟨N,hN⟩ := W.alternate
  refine ⟨⟨_,lift_core_perfect I f X Y Z F _ M hf hy hz hM⟩,?_⟩
  exact ⟨_,by simpa only [liftSignedPiece_cup] using lift_core_perfect I f X Y Z F _ N hf hy hz hN⟩

end DenseCyclicSums
