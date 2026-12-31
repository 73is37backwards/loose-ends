module
public import problems.dense_cyclic_sums.lean.MatchingOperations
public import problems.dense_cyclic_sums.lean.AbsorptionGlue

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [AddCommGroup G]

def instancePiece (I : DenseInstance G C) : AbsPiece G C := ⟨I.X,I.Y,I.Z⟩

def pieceCharge (I : DenseInstance G C) (P : AbsPiece G C) : G :=
  (DenseInstance.mk I.label P.x P.y P.z).charge

theorem perfect_piece_card {I : DenseInstance G C} {P : AbsPiece G C} {M : Finset (Edge G C)}
    (h : PerfectOn I P M) : P.x.card=M.card ∧ P.y.card=M.card ∧ P.z.card=M.card := by
  obtain ⟨_,hm,hp⟩ := h
  rw [← hp]
  exact ⟨hm.card_coveredX,hm.card_coveredY,hm.card_coveredZ⟩

theorem perfect_piece_charge {I : DenseInstance G C} {P : AbsPiece G C} {M : Finset (Edge G C)}
    (h : PerfectOn I P M) : pieceCharge I P=0 := by
  obtain ⟨hM,hm,hp⟩ := h
  rw [← hp]
  unfold pieceCharge DenseInstance.charge
  exact sub_eq_zero.mpr (matching_charge (I:=I) hM hm)

theorem perfect_piece_sub {I : DenseInstance G C} {P : AbsPiece G C} {M : Finset (Edge G C)}
    (h : PerfectOn I P M) : P.sub (instancePiece I) := by
  obtain ⟨hM,_,hp⟩ := h
  rw [← hp]
  exact ⟨coveredX_subset hM,coveredY_subset hM,coveredZ_subset hM⟩

/-- The completion step: an absorber for every small balanced zero-charge
piece, together with a near-perfect matching after its removal, yields a full
matching. The existence of such an absorber is not assumed in the final
application: it is constructed separately. -/
theorem finish_nearfull (I : DenseInstance G C) (A : AbsPiece G C)
    (hXY : I.X.card=I.Y.card) (hXZ : I.X.card=I.Z.card) (hcharge : I.charge=0)
    (η : ℝ) (N : ℕ)
    (hA : ∃ M, PerfectOn I A M)
    (hAbs : ∀ S : AbsPiece G C, S.sub (instancePiece I) → A.disj S →
      S.x.card=S.y.card → S.x.card=S.z.card → pieceCharge I S=0 →
      (S.x.card:ℝ)≤η*N → AbsorbsPiece I A S)
    (M : Finset (Edge G C)) (hM : M⊆(I.removeParts A.x A.y A.z).edges)
    (hm : IsMatching M) (hnear : ((I.removeParts A.x A.y A.z).X.card:ℝ) - M.card≤η*N) :
    ∃ T : Finset (Edge G C), T⊆I.edges ∧ IsMatching T ∧ T.card=I.X.card := by
  obtain ⟨MA,hMA⟩ := hA
  have hAsub := perfect_piece_sub hMA
  have hAcard := perfect_piece_card hMA
  let I₁ := I.removeParts A.x A.y A.z
  have hI₁ : I₁=I.residual MA := by
    obtain ⟨_,_,hp⟩ := hMA
    dsimp [I₁, DenseInstance.residual]
    rw [← hp]
    rfl
  have hI₁x : I₁.X.card=I.X.card-MA.card := hI₁ ▸ I.residual_cardX hMA.1 hMA.2.1
  have hI₁y : I₁.Y.card=I.Y.card-MA.card := hI₁ ▸ I.residual_cardY hMA.1 hMA.2.1
  have hI₁z : I₁.Z.card=I.Z.card-MA.card := hI₁ ▸ I.residual_cardZ hMA.1 hMA.2.1
  have hI₁charge : I₁.charge=0 := by rw [hI₁,I.charge_residual hMA.1 hMA.2.1,hcharge]
  let I₂ := I₁.residual M
  let S := instancePiece I₂
  have hSxy : S.x.card=S.y.card := by
    change I₂.X.card=I₂.Y.card
    rw [I₁.residual_cardX hM hm,I₁.residual_cardY hM hm,hI₁x,hI₁y,hXY]
  have hSxz : S.x.card=S.z.card := by
    change I₂.X.card=I₂.Z.card
    rw [I₁.residual_cardX hM hm,I₁.residual_cardZ hM hm,hI₁x,hI₁z,hXZ]
  have hScharge : pieceCharge I S=0 := by
    change I₂.charge=0
    rw [I₁.charge_residual hM hm,hI₁charge]
  have hSsub : S.sub (instancePiece I) := by
    refine ⟨?_,?_,?_⟩ <;> exact sdiff_subset.trans sdiff_subset
  have hSdisj : A.disj S := by
    refine ⟨?_,?_,?_⟩ <;> exact Finset.disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (mem_sdiff.mp h').1).2 h
  have hMle : M.card≤I₁.X.card := by
    rw [← hm.card_coveredX]
    exact card_le_card (coveredX_subset hM)
  have hSsize : (S.x.card:ℝ)≤η*N := by
    change (I₂.X.card:ℝ)≤η*N
    rw [I₁.residual_cardX hM hm,Nat.cast_sub hMle]
    exact hnear
  obtain ⟨_,_,T,hT⟩ := hAbs S hSsub hSdisj hSxy hSxz hScharge hSsize
  have hTcard : T.card=A.x.card+S.x.card := by
    have ht := (perfect_piece_card hT).1
    change (A.x∪S.x).card=T.card at ht
    rw [card_union_of_disjoint hSdisj.1] at ht
    exact ht.symm
  have hMorig : M⊆I.edges := hM.trans (I.removeParts_edges_subset _ _ _)
  have hdisj : (edgePiece M).disj (edgePiece T) := by
    rw [hT.2.2]
    refine ⟨?_,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      rcases mem_union.mp hx' with ha|hs
      · exact (mem_sdiff.mp (coveredX_subset hM hx)).2 ha
      · exact (mem_sdiff.mp hs).2 hx
    · apply Finset.disjoint_left.mpr
      intro y hy hy'
      rcases mem_union.mp hy' with ha|hs
      · exact (mem_sdiff.mp (coveredY_subset hM hy)).2 ha
      · exact (mem_sdiff.mp hs).2 hy
    · apply Finset.disjoint_left.mpr
      intro z hz hz'
      rcases mem_union.mp hz' with ha|hs
      · exact (mem_sdiff.mp (coveredZ_subset hM hz)).2 ha
      · exact (mem_sdiff.mp hs).2 hz
  have hEdgesDisj : Disjoint M T := Finset.disjoint_left.mpr fun e he ht =>
    Finset.disjoint_left.mp hdisj.1 (mem_image_of_mem Prod.fst he) (mem_image_of_mem Prod.fst ht)
  refine ⟨M∪T,union_subset hMorig hT.1,matching_union_disj hm hT.2.1 hdisj,?_⟩
  rw [card_union_of_disjoint hEdgesDisj,hTcard,hAcard.1]
  change M.card+(MA.card+I₂.X.card)=I.X.card
  rw [I₁.residual_cardX hM hm,hI₁x]
  have hMAle : MA.card≤I.X.card := by
    rw [← hMA.2.1.card_coveredX]
    exact card_le_card (coveredX_subset hMA.1)
  omega

end DenseCyclicSums
