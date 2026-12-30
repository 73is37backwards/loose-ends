module
public import problems.dense_cyclic_sums.lean.MarkedCandidateAdapter

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq C]

def markedChoices {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (F : SourceForm X Y Z) : Finset (SourceForm X Y Z × Fin q) := by
  classical
  exact (K.s F).image (fun i => (F,i))

theorem mem_markedChoices {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (F : SourceForm X Y Z) (j : SourceForm X Y Z×Fin q) :
    j∈markedChoices K F ↔ j.1=F ∧ j.2∈K.s F := by
  classical
  rcases j with ⟨f,i⟩
  simp [markedChoices,Prod.ext_iff,eq_comm,and_comm]

theorem markedChoices_card {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (F : SourceForm X Y Z) :
    (markedChoices K F).card=(K.s F).card := by
  classical
  unfold markedChoices
  exact Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.snd h)

theorem marked_two_phase_selection
    {X Y Z : Finset G} {ell : ℕ} {param : Fin ell→G×G}
    {ε β : ℝ} {D q N : ℕ} [NeZero q]
    (K : SourceMarkedCatalogue X Y Z param ε β D q N)
    (I : DenseInstance G C) (f : G→C) {m : ℕ}
    (a b c t : Fin (m+1)→G)
    (x : Fin (m+1)→C) (y z : Fin (m+1)→G)
    (hcharge : ∑ i, (a i+b i+c i)=0) (ht : t=formalPotential (fun i=>a i+b i+c i))
    (hX : ∀ i,a i∈X) (hY : ∀ i,b i∈Y) (hZ : ∀ i,c i∈Z)
    (hx : ∀ i,x i∈I.X ∧ I.label (x i)=a i)
    (hyz : ∀ i,b i=y i) (hzz : ∀ i,c i= -z i)
    (hxi : Function.Injective x) (hyi : Function.Injective y) (hzi : Function.Injective z)
    (hf : ∀ a ∈ X,f a∈I.X ∧ I.label (f a)=a)
    (hy : Y⊆I.Y) (hz : Z.image Neg.neg⊆I.Z)
    (hN : 54≤N)
    (hbudget : ∀ F, (tagPiece (pieceUnion Finset.univ (externalPhysical x y z))).card+
      5*(m+1)*(2*N)<(K.s F).card) :
    ∃ (L : FormalActive (m+1)→SourceForm X Y Z×Fin q)
      (R : Fin (m+1)×Bool→SourceForm X Y Z×Fin q),
      (∀ j,(L j).2∈K.s (L j).1) ∧ (∀ j,(R j).2∈K.s (R j).1) ∧
      (∀ i j,i≠j→Disjoint (K.A (L i).1 (L i).2).vertices (K.A (L j).1 (L j).2).vertices) ∧
      (∀ i j,i≠j→Disjoint (K.A (R i).1 (R i).2).vertices (K.A (R j).1 (R j).2).vertices) ∧
      (∀ i j,Disjoint (K.A (L i).1 (L i).2).vertices (K.A (R j).1 (R j).2).vertices) ∧
      AbsorbsPiece I
        ((pieceUnion Finset.univ (fun j=>K.actualPiece f (L j).1 (L j).2)).cup
          (pieceUnion Finset.univ (fun j=>K.actualPiece f (R j).1 (R j).2)))
        (pieceUnion Finset.univ (externalPhysical x y z)) := by
  classical
  let A (j : FormalActive (m+1)) := actualCoreActiveForm a b c t X Y Z hcharge ht hX hY hZ j
  let Q := SourceForm X Y Z × Fin q
  let : Nonempty Q := ⟨(.inl (A (.inl 0)),0)⟩
  let FL (j : FormalActive (m+1)) := markedChoices K (.inl (A j))
  let repOK := formalPairValid a b c t X Y Z f
  let rep (v : Q) : FormalHelper (m+1)→AbsPiece G C :=
    match v.1 with
    | .inl A' => let W := K.raw.active A' v.2
                 activeCandidateRep a b c t f W.u0 W.v0 W.w0
    | .inr _ => fun _=>AbsPiece.empty
  let FR (p : FormalHelper (m+1)→AbsPiece G C) (j : Fin (m+1)×Bool) : Finset Q :=
    if h : (∀ h,repOK h (p h)) ∧ (∀ h k,h≠k→(p h).disj (p k)) then
      markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p h.1 h.2 j))
    else ∅
  let R0 (v : Q) := K.actualPiece f v.1 v.2
  let U0 (v : Q) := K.actualSupport f v.1 v.2
  have hL : ∀ j v,v∈FL j→ActivatedCandidate I j (externalPhysical x y z j)
      (R0 v) (U0 v) (rep v) repOK := by
    intro j v hv
    obtain ⟨h1,h2⟩ := (mem_markedChoices K _ v).mp hv
    rcases v with ⟨F,i⟩
    change F=.inl (A j) at h1
    subst F
    have H := K.active_candidate I f a b c t hcharge ht hX hY hZ j
      (x (activeExternalIndex j))
      (by intro hm; rcases j with j|j
          · simp [activeMode] at hm
          · rcases j with j|j
            · simpa [activeExternalIndex,formalActiveX,formalLabelX] using hx j
            · simp [activeMode] at hm)
      hf hy hz i h2
    dsimp only at H
    rw [show physicalExternal (activeMode j) (x (activeExternalIndex j)) (A j).b (A j).c = externalPhysical x y z j from externalPhysical_eq x y z a b c t j hyz hzz] at H
    exact H
  have hSize (F : SourceForm X Y Z) (v : Q) (hv : v∈markedChoices K F) :
      (U0 v).card≤2*N := by
    obtain ⟨h1,h2⟩ := (mem_markedChoices K F v).mp hv
    exact Finset.card_image_le.trans (by simpa [h1] using K.support_card hN h2)
  have hDisj (F : SourceForm X Y Z) (v w : Q) (hv : v∈markedChoices K F)
      (hw : w∈markedChoices K F) (hn : v≠w) :
      Disjoint (U0 v) (U0 w) := by
    obtain ⟨h1,h2⟩ := (mem_markedChoices K F v).mp hv
    obtain ⟨h3,h4⟩ := (mem_markedChoices K F w).mp hw
    have hne : v.2≠w.2 := fun h=>hn (Prod.ext (h1.trans h3.symm) h)
    simpa [U0,h1,h3] using K.actual_support_disj I f F v.2 w.2 h2 h4 hne hf hy hz
  have hCard (F : SourceForm X Y Z) :
      (tagPiece (pieceUnion Finset.univ (externalPhysical x y z))).card+
        5*(m+1)*(2*N)<(markedChoices K F).card := by
    rw [markedChoices_card];exact hbudget F
  have hR : ∀ p : FormalHelper (m+1)→AbsPiece G C,
      (∀ h,repOK h (p h))→(∀ h k,h≠k→(p h).disj (p k))→
      ∀ j v,v∈FR p j→BaseCandidate I j (R0 v) (U0 v) p := by
    intro p hp hd j v hv
    have h : (∀ h,repOK h (p h)) ∧ (∀ h k,h≠k→(p h).disj (p k)) := ⟨hp,hd⟩
    rw [show FR p j=markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p hp hd j)) by dsimp only [FR]; rw [dite_eq_left h]] at hv
    obtain ⟨h1,h2⟩ := (mem_markedChoices K _ v).mp hv
    rcases v with ⟨F,i⟩
    change F=.inr _ at h1
    subst F
    exact K.base_candidate I f a b c t p hp hd j hf hy hz i h2
  have hRSize : ∀ p j v,v∈FR p j→(U0 v).card≤2*N := by
    intro p j v hv
    by_cases h : (∀ h,repOK h (p h)) ∧ (∀ h k,h≠k→(p h).disj (p k))
    · exact hSize _ _ (by rw [show FR p j=markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p h.1 h.2 j)) by dsimp only [FR]; rw [dite_eq_left h]] at hv; exact hv)
    · rw [show FR p j=∅ by dsimp only [FR]; rw [dite_eq_right h]] at hv
      exact False.elim (Finset.notMem_empty _ hv)
  have hRDisj : ∀ p j v w,v∈FR p j→w∈FR p j→v≠w→Disjoint (U0 v) (U0 w) := by
    intro p j v w hv hw hn
    by_cases h : (∀ h,repOK h (p h)) ∧ (∀ h k,h≠k→(p h).disj (p k))
    · exact hDisj (.inr (actualCoreBaseForm a b c t X Y Z f p h.1 h.2 j)) _ _
        (by rw [show FR p j=markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p h.1 h.2 j)) by dsimp only [FR]; rw [dite_eq_left h]] at hv; exact hv) (by rw [show FR p j=markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p h.1 h.2 j)) by dsimp only [FR]; rw [dite_eq_left h]] at hw; exact hw) hn
    · rw [show FR p j=∅ by dsimp only [FR]; rw [dite_eq_right h]] at hv
      exact False.elim (Finset.notMem_empty _ hv)
  have hRCard : ∀ p : FormalHelper (m+1)→AbsPiece G C,
      (∀ h,repOK h (p h))→(∀ h k,h≠k→(p h).disj (p k))→∀ j,
      (tagPiece (pieceUnion Finset.univ (externalPhysical x y z))).card+
      5*(m+1)*(2*N)<(FR p j).card := by
    intro p hp hd j
    have h : (∀ h,repOK h (p h)) ∧ (∀ h k,h≠k→(p h).disj (p k)) := ⟨hp,hd⟩
    rw [show FR p j=markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p hp hd j)) by dsimp only [FR]; rw [dite_eq_left h]]
    exact hCard _
  obtain ⟨L,p,R,hLmem,hRmem,hrep,hLL,hRR,hLR,hLA,hRA,hAbs⟩ :=
    two_phase_absorption I (externalPhysical x y z) (externalPhysical_disj x y z hxi hyi hzi)
      FL R0 U0 rep repOK FR R0 U0 hL (fun j=>hSize (.inl (A j)))
      (fun j=>hDisj (.inl (A j))) (fun j=>hCard (.inl (A j))) hR hRSize hRDisj hRCard
  have hLm j : (L j).2∈K.s (L j).1 := by
    obtain ⟨h1,h2⟩ := (mem_markedChoices K _ _).mp (hLmem j)
    simpa [h1] using h2
  have hRm j : (R j).2∈K.s (R j).1 := by
    have H := hRmem j
    by_cases h : (∀ h,repOK h (p h)) ∧ (∀ h k,h≠k→(p h).disj (p k))
    · rw [show FR p j=markedChoices K (.inr (actualCoreBaseForm a b c t X Y Z f p h.1 h.2 j)) by dsimp only [FR]; rw [dite_eq_left h]] at H
      obtain ⟨h1,h2⟩ := (mem_markedChoices K _ _).mp H
      simpa [h1] using h2
    · rw [show FR p j=∅ by dsimp only [FR]; rw [dite_eq_right h]] at H
      exact False.elim (Finset.notMem_empty _ H)
  have hBack (v w : Q) (h : Disjoint (U0 v) (U0 w)) :
      Disjoint (K.A v.1 v.2).vertices (K.A w.1 w.2).vertices := by
    apply Finset.disjoint_left.mpr
    intro z hv hw
    exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem _ hv) (Finset.mem_image_of_mem _ hw)
  exact ⟨L,R,hLm,hRm,fun i j h=>hBack _ _ (hLL i j h),
    fun i j h=>hBack _ _ (hRR i j h),fun i j=>hBack _ _ (hLR i j),hAbs⟩

end DenseCyclicSums
