module
public import problems.dense_cyclic_sums.lean.ActualCandidateAdapter
public import problems.dense_cyclic_sums.lean.SourceMarkedFromBudget
public import problems.dense_cyclic_sums.lean.CatalogueBalance

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq C]

omit [Fintype G] in
theorem lift_signed_disjoint_two_maps (I : DenseInstance G C)
    (f g : G → C) (P Q : AbsPiece G G) (h : P.disj Q)
    (hf : ∀ a ∈ P.x,I.label (f a)=a) (hg : ∀ a ∈ Q.x,I.label (g a)=a) :
    (liftSignedPiece f P).disj (liftSignedPiece g Q) := by
  refine ⟨?_,h.2.1,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hy
    have H := congrArg I.label (ha'.trans hb'.symm)
    rw [hf a ha,hg b hb] at H
    exact Finset.disjoint_left.mp h.1 ha (H ▸ hb)
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp h.2.2 ha (neg_injective (ha'.trans hb'.symm) ▸ hb)

omit [Fintype G] in
theorem lift_external_disjoint (I : DenseInstance G C) (f : G → C)
    (X : Finset G) (P : AbsPiece G G)
    (mode : Fin 4) (a b c : G) (x : C)
    (h : P.disj (signedExternal mode a b c))
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hP : P.x⊆X) (hx : mode=1 → x∈I.X ∧ I.label x=a)
    (ha : mode=1 → a∈X) :
    (liftSignedPiece f P).disj (physicalExternal mode x b c) := by
  rw [← localRepresentative_external mode f a b c x]
  apply lift_signed_disjoint_two_maps I f _ P _ h (fun z hz => (hf z (hP hz)).2)
  intro z hz
  have H := localRepresentative_valid I mode f a x X hf hx
  apply (H z _).2
  fin_cases mode <;> simp [signedExternal,xExternal,AbsPiece.empty] at hz
  · exact hz ▸ ha rfl

def SourceMarkedCatalogue.partnerPiece {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (F : SourceForm X Y Z) (i : Fin q) : AbsPiece G G :=
  signedVertsPiece (partnerImageUnion (indexedPartnerPerm param) signedEdgeVerts
    (K.raw.matching F i) (K.idx F i))

def SourceMarkedCatalogue.actualPiece {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (f : G→C) (F : SourceForm X Y Z) (i : Fin q) : AbsPiece G C :=
  (liftSignedPiece f (K.raw.occupied F i)).cup (liftSignedPiece f (K.partnerPiece F i))

def SourceMarkedCatalogue.actualSupport {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (f : G→C) (F : SourceForm X Y Z) (i : Fin q) : Finset (AbsVertex G C) :=
  (K.A F i).vertices.image (liftPartnerVertex f)

theorem SourceMarkedCatalogue.lift_data {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (I : DenseInstance G C) (f : G→C) (F : SourceForm X Y Z) (i : Fin q) (hi : i∈K.s F)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    (liftSignedPiece f (K.partnerPiece F i)).disj (liftSignedPiece f (K.raw.occupied F i)) ∧
    (K.partnerPiece F i).disj (K.raw.avoid F i) ∧
    (∃ M, PerfectOn I (liftSignedPiece f (K.partnerPiece F i)) M) ∧
    tagPiece (K.actualPiece f F i)=K.actualSupport f F i ∧
    (K.A F i).vertices⊆signedPieceVerts ⟨X,Y,Z⟩ :=
  marked_lift_support I X Y Z f param ε _ _ _ _ _ _ (K.raw.matching_perfect F i) (K.good F i hi).1 hf hy hz

theorem SourceMarkedCatalogue.actual_support_disj {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (I : DenseInstance G C) (f : G→C) (F : SourceForm X Y Z) (i k : Fin q)
    (hi : i∈K.s F) (hk : k∈K.s F) (hne : i≠k)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z) :
    Disjoint (K.actualSupport f F i) (K.actualSupport f F k) := by
  apply lift_support_disjoint I f X (fun a ha => (hf a ha).2)
  · intro v hv h0
    have H := (K.lift_data I f F i hi hf hy hz).2.2.2.2 hv
    simpa [mem_signedPieceVerts,h0] using H
  · intro v hv h0
    have H := (K.lift_data I f F k hk hf hy hz).2.2.2.2 hv
    simpa [mem_signedPieceVerts,h0] using H
  · exact K.disj F i hi k hk hne

theorem SourceMarkedCatalogue.active_candidate {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (I : DenseInstance G C) (f : G→C) {m : ℕ} (a b c t : Fin (m+1)→G)
    (hcharge : ∑ i, (a i+b i+c i)=0) (ht : t=formalPotential (fun i=>a i+b i+c i))
    (hX : ∀ i,a i∈X) (hY : ∀ i,b i∈Y) (hZ : ∀ i,c i∈Z)
    (j : FormalActive (m+1)) (x : C)
    (hx : activeMode j=1 → x∈I.X ∧ I.label x=formalLabelX a b t (formalActiveX _ j))
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (i : Fin q)
    (hi : i∈K.s (.inl (actualCoreActiveForm a b c t X Y Z hcharge ht hX hY hZ j))) :
    let A := actualCoreActiveForm a b c t X Y Z hcharge ht hX hY hZ j
    let W := K.raw.active A i
    ActivatedCandidate I j (physicalExternal (activeMode j) x A.b A.c)
      (K.actualPiece f (.inl A) i) (K.actualSupport f (.inl A) i)
      (activeCandidateRep a b c t f W.u0 W.v0 W.w0) (formalPairValid a b c t X Y Z f) := by
  dsimp only
  let A := actualCoreActiveForm a b c t X Y Z hcharge ht hX hY hZ j
  have H := K.lift_data I f (.inl A) i hi hf hy hz
  have hP := core_perfect_piece_subset (chosenPartnerMatching_perfect (K.good (.inl A) i hi).1)
  exact actual_activated_candidate I a b c t X Y Z hcharge ht hX hY hZ j _
    (K.raw.active A i) f x hf hx hy hz _ H.2.2.1 H.1
    (lift_external_disjoint I f X _ A.mode A.a A.b A.c x H.2.1 hf hP.1 hx A.hx)
    _ (le_of_eq H.2.2.2.1)

theorem SourceMarkedCatalogue.base_candidate {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (I : DenseInstance G C) (f : G→C) {m : ℕ} (a b c t : Fin m→G)
    (p : FormalHelper m→AbsPiece G C)
    (hp : ∀ h,formalPairValid a b c t X Y Z f h (p h)) (hd : ∀ h k,h≠k→(p h).disj (p k))
    (j : Fin m×Bool)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (i : Fin q) (hi : i∈K.s (.inr (actualCoreBaseForm a b c t X Y Z f p hp hd j))) :
    let A := actualCoreBaseForm a b c t X Y Z f p hp hd j
    BaseCandidate I j (K.actualPiece f (.inr A) i) (K.actualSupport f (.inr A) i) p := by
  dsimp only
  let A := actualCoreBaseForm a b c t X Y Z f p hp hd j
  have H := K.lift_data I f (.inr A) i hi hf hy hz
  have hP := core_perfect_piece_subset (chosenPartnerMatching_perfect (K.good (.inr A) i hi).1)
  have hO := coreHasPerfect_sub_core (K.raw.base A i).alternate
  have hOld : A.olds.sub ⟨X,Y,Z⟩ := AbsPiece.sub_trans (AbsPiece.cup_sub_right _ _) hO
  have hPO := liftSignedPiece_disjoint I f H.2.1
    (fun z hz=>(hf z (hP.1 hz)).2) (fun z hz=>(hf z (hOld.1 hz)).2)
  change (liftSignedPiece f (K.partnerPiece (.inr A) i)).disj (liftSignedPiece f A.olds) at hPO
  rw [actualCoreBaseForm_olds] at hPO
  exact actual_base_candidate I a b c t X Y Z f p hp hd j _ (K.raw.base A i) hf hy hz _
    H.2.2.1 H.1 hPO _ (le_of_eq H.2.2.2.1)

end DenseCyclicSums
