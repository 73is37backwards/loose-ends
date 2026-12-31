module
public import problems.dense_cyclic_sums.lean.TwoPhaseAbsorption
public import problems.dense_cyclic_sums.lean.TemplateBudget

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

/-- At most one member of a pairwise disjoint family meets a given vertex;
the entire banned set can therefore eliminate at most its own cardinality
of choices. -/
theorem disjoint_family_filter_card (F : Finset A) (U : A→Finset V) (B : Finset V)
    (hD : ∀ a∈F,∀ b∈F,a≠b→Disjoint (U a) (U b)) :
    F.card≤(F.filter fun a=>Disjoint (U a) B).card+B.card := by
  classical
  let T := F.filter fun a=>¬Disjoint (U a) B
  have hex (a : T) : ∃ v, v∈U a.1 ∧ v∈B :=
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp a.2).2
  choose v hv using hex
  let f : T→B := fun a=>⟨v a,(hv a).2⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_contra hn
    have H : v a=v b := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (hD a.1 (Finset.mem_filter.mp a.2).1
      b.1 (Finset.mem_filter.mp b.2).1 hn) (hv a).1 (H.symm ▸ (hv b).1)
  have hc : T.card≤B.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have H := Finset.card_filter_add_card_filter_not (s:=F) (fun a=>Disjoint (U a) B)
  change (F.filter fun a=>Disjoint (U a) B).card+T.card=F.card at H
  omega

variable {G C Q T : Type*} [DecidableEq G] [DecidableEq C] [DecidableEq Q] [DecidableEq T]
  [Nonempty Q] [Nonempty T] [Add G]

omit [Add G] in
theorem tagPiece_card (A : AbsPiece G C) : (tagPiece A).card=templateVertexCount A := by
  have hX : (A.x.image (Sum.inl : C→AbsVertex G C)).card=A.x.card :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have hY : (A.y.image (fun y=>Sum.inr (Sum.inl y) : G→AbsVertex G C)).card=A.y.card :=
    Finset.card_image_of_injective _ (fun _ _ h=>Sum.inl_injective (Sum.inr_injective h))
  have hZ : (A.z.image (fun z=>Sum.inr (Sum.inr z) : G→AbsVertex G C)).card=A.z.card :=
    Finset.card_image_of_injective _ (fun _ _ h=>Sum.inr_injective (Sum.inr_injective h))
  have dXY : Disjoint (A.x.image (Sum.inl : C→AbsVertex G C))
      (A.y.image (fun y=>Sum.inr (Sum.inl y))) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    simp at hw
  have dXZ : Disjoint (A.x.image (Sum.inl : C→AbsVertex G C))
      (A.z.image (fun z=>Sum.inr (Sum.inr z))) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    simp at hw
  have dYZ : Disjoint (A.y.image (fun y=>Sum.inr (Sum.inl y) : G→AbsVertex G C))
      (A.z.image (fun z=>Sum.inr (Sum.inr z))) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    simp at hw
  unfold tagPiece templateVertexCount
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dXZ,dYZ⟩),
    Finset.card_union_of_disjoint dXY,hX,hY,hZ]

/-- Two-phase absorption with any additional physical ban. This is obtained
by explicit filtering of the ordinary raw local candidate families; all
replacement bookkeeping remains exactly the same as in §6.5. -/
theorem raw_two_phase_with_ban (I : DenseInstance G C) {m N : ℕ}
    (S : FormalActive m→AbsPiece G C) (ban : AbsPiece G C)
    (hS : ∀ i j,i≠j→(S i).disj (S j))
    (FL : FormalActive m→Finset Q) (RL : Q→AbsPiece G C)
    (UL : Q→Finset (AbsVertex G C)) (rep : Q→FormalHelper m→AbsPiece G C)
    (repOK : FormalHelper m→AbsPiece G C→Prop)
    (FR : (FormalHelper m→AbsPiece G C) → (Fin m×Bool)→Finset T)
    (RR : T→AbsPiece G C) (UR : T→Finset (AbsVertex G C))
    (hL : ∀ i q,q∈FL i→ActivatedCandidate I i (S i) (RL q) (UL q) (rep q) repOK)
    (hLSize : ∀ i q,q∈FL i→(UL q).card≤N)
    (hLDisj : ∀ i q,q∈FL i→∀ r,r∈FL i→q≠r→Disjoint (UL q) (UL r))
    (hLCard : ∀ i,(tagPiece (pieceUnion Finset.univ S)).card+5*m*N+(tagPiece ban).card<(FL i).card)
    (hR : ∀ p : FormalHelper m→AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h≠j→(p h).disj (p j)) →
      ∀ i q,q∈FR p i→BaseCandidate I i (RR q) (UR q) p)
    (hRSize : ∀ p i q,q∈FR p i→(UR q).card≤N)
    (hRDisj : ∀ p i q,q∈FR p i→∀ r,r∈FR p i→q≠r→Disjoint (UR q) (UR r))
    (hRCard : ∀ p : FormalHelper m→AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h≠j→(p h).disj (p j)) →
      ∀ i,(tagPiece (pieceUnion Finset.univ S)).card+5*m*N+(tagPiece ban).card<(FR p i).card) :
    ∃ R : AbsPiece G C, R.disj ban ∧ AbsorbsPiece I R (pieceUnion Finset.univ S) ∧
      templateVertexCount R≤5*m*N := by
  classical
  let FL' (i:FormalActive m) := (FL i).filter (fun q=>Disjoint (UL q) (tagPiece ban))
  let FR' (p:FormalHelper m→AbsPiece G C) (i:Fin m×Bool) :=
    (FR p i).filter (fun q=>Disjoint (UR q) (tagPiece ban))
  have hl (i) (q) (hq:q∈FL' i) : q∈FL i := (Finset.mem_filter.mp hq).1
  have hr p i q (hq:q∈FR' p i) : q∈FR p i := (Finset.mem_filter.mp hq).1
  have hLc : ∀ i,(tagPiece (pieceUnion Finset.univ S)).card+5*m*N<(FL' i).card := by
    intro i
    have H := disjoint_family_filter_card (FL i) UL (tagPiece ban)
      (fun a ha b hb=>hLDisj i a ha b hb)
    change (FL i).card≤(FL' i).card+(tagPiece ban).card at H
    exact (by have HH := hLCard i; omega)
  have hRc : ∀ p : FormalHelper m→AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h≠j→(p h).disj (p j)) →
      ∀ i,(tagPiece (pieceUnion Finset.univ S)).card+5*m*N<(FR' p i).card := by
    intro p hp hd i
    have H := disjoint_family_filter_card (FR p i) UR (tagPiece ban)
      (fun a ha b hb=>hRDisj p i a ha b hb)
    change (FR p i).card≤(FR' p i).card+(tagPiece ban).card at H
    exact (by have HH := hRCard p hp hd i; omega)
  obtain ⟨fL,p,fR,hfl,hfr,hp,hld,hrd,hlr,_,_,hAbs⟩ :=
    two_phase_absorption I S hS FL' RL UL rep repOK FR' RR UR
      (fun i q hq=>hL i q (hl i q hq))
      (fun i q hq=>hLSize i q (hl i q hq))
      (fun i q r hq hq' hne =>hLDisj i q (hl i q hq) r (hl i r hq') hne)
      hLc
      (fun p hp hd i q hq=>hR p hp hd i q (hr p i q hq))
      (fun p i q hq=>hRSize p i q (hr p i q hq))
      (fun p i q r hq hq' hne=>hRDisj p i q (hr p i q hq) r (hr p i r hq') hne)
      hRc
  let R := (pieceUnion Finset.univ (fun i=>RL (fL i))).cup
    (pieceUnion Finset.univ (fun i=>RR (fR i)))
  have hpOK : ∀ h,repOK h (p h) := by
    intro h
    rw [hp h]
    exact (hL _ _ (hl _ _ (hfl _))).pairOK h rfl
  have hsub : ∀ h,(p h).sub (RL (fL (helperActiveOwner h))) := by
    intro h
    rw [hp h]
    exact (hL _ _ (hl _ _ (hfl _))).pairInside h rfl
  have hpD : ∀ h j,h≠j→(p h).disj (p j) := by
    intro h j hne
    by_cases howner : helperActiveOwner h=helperActiveOwner j
    · rw [hp h,hp j,←howner]
      exact (hL _ _ (hl _ _ (hfl _))).pairDisjoint h j rfl howner.symm hne
    · apply piece_sub_disj
      · exact (tagPiece_sub.mpr (hsub h)).trans (hL _ _ (hl _ _ (hfl _))).inside
      · exact (tagPiece_sub.mpr (hsub j)).trans (hL _ _ (hl _ _ (hfl _))).inside
      · exact hld _ _ howner
  have hLI (i : FormalActive m) : tagPiece (RL (fL i))⊆UL (fL i) :=
    (hL i _ (hl _ _ (hfl i))).inside
  have hRI (i : Fin m×Bool) : tagPiece (RR (fR i))⊆UR (fR i) :=
    (hR p hpOK hpD i _ (hr _ _ _ (hfr i))).inside
  have hLD (i : FormalActive m) : (RL (fL i)).disj ban := by
    apply tagPiece_disj.mp
    exact Finset.disjoint_of_subset_left (hLI i) (Finset.mem_filter.mp (hfl i)).2
  have hRD (i : Fin m×Bool) : (RR (fR i)).disj ban := by
    apply tagPiece_disj.mp
    exact Finset.disjoint_of_subset_left (hRI i) (Finset.mem_filter.mp (hfr i)).2
  have hRd : R.disj ban := piece_disj_cup_left
    (piece_disj_symm (piece_disj_union ban Finset.univ _ (fun i _=>piece_disj_symm (hLD i))))
    (piece_disj_symm (piece_disj_union ban Finset.univ _ (fun i _=>piece_disj_symm (hRD i))))
  have hLsz (i : FormalActive m) : templateVertexCount (RL (fL i))≤N := by
    rw [←tagPiece_card]
    exact (Finset.card_le_card (hLI i)).trans (hLSize _ _ (hl _ _ (hfl i)))
  have hRsz (i : Fin m×Bool) : templateVertexCount (RR (fR i))≤N := by
    rw [←tagPiece_card]
    exact (Finset.card_le_card (hRI i)).trans (hRSize _ _ _ (hr _ _ _ (hfr i)))
  have hsL := templateVertexCount_union_bound (Finset.univ : Finset (FormalActive m))
    (fun i => RL (fL i)) N (fun i _=>hLsz i)
  have hsR := templateVertexCount_union_bound (Finset.univ : Finset (Fin m×Bool))
    (fun i=> RR (fR i)) N (fun i _=>hRsz i)
  have hcL : (Finset.univ : Finset (FormalActive m)).card=3*m := by simp [FormalActive]; omega
  have hcR : (Finset.univ : Finset (Fin m×Bool)).card=2*m := by simp; omega
  rw [hcL] at hsL
  rw [hcR] at hsR
  refine ⟨R,hRd,hAbs,?_⟩
  exact (templateVertexCount_cup _ _).trans ((Nat.add_le_add hsL hsR).trans (by ring_nf; omega))

end DenseCyclicSums
