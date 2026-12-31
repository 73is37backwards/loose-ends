module
public import problems.dense_cyclic_sums.lean.TwoPhaseBan

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [Add G]

/-- Indexing the concrete local families directly by Fin r avoids quotienting
or identifying different helpers. The physical representative map remains
part of each first-stage candidate. -/
theorem raw_absorber_from_indexed_families (I : DenseInstance G C)
    {m N r : ℕ} [NeZero r] (S : FormalActive m→AbsPiece G C) (ban : AbsPiece G C)
    (hS : ∀ i j,i≠j→(S i).disj (S j))
    (L : FormalActive m→Fin r→AbsPiece G C)
    (rep : FormalActive m→Fin r→FormalHelper m→AbsPiece G C)
    (repOK : FormalHelper m→AbsPiece G C→Prop)
    (R : (FormalHelper m→AbsPiece G C)→(Fin m×Bool)→Fin r→AbsPiece G C)
    (hL : ∀ i j,ActivatedCandidate I i (S i) (L i j) (tagPiece (L i j)) (rep i j) repOK)
    (hLsize : ∀ i j,templateVertexCount (L i j)≤N)
    (hLdisj : ∀ i j k,j≠k→(L i j).disj (L i k))
    (hR : ∀ p : FormalHelper m→AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h≠j→(p h).disj (p j)) →
      ∀ i j,BaseCandidate I i (R p i j) (tagPiece (R p i j)) p)
    (hRsize : ∀ p : FormalHelper m→AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h≠j→(p h).disj (p j)) →
      ∀ i j,templateVertexCount (R p i j)≤N)
    (hRdisj : ∀ p : FormalHelper m→AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h≠j→(p h).disj (p j)) →
      ∀ i j k,j≠k→(R p i j).disj (R p i k))
    (hcount : templateVertexCount (pieceUnion Finset.univ S)+5*m*N+templateVertexCount ban<r) :
    ∃ W : AbsPiece G C, W.disj ban ∧ AbsorbsPiece I W (pieceUnion Finset.univ S) ∧
      templateVertexCount W≤5*m*N := by
  classical
  let Q := Fin r × (AbsPiece G C × (FormalHelper m→AbsPiece G C))
  let T := Fin r × AbsPiece G C
  have : Nonempty Q := ⟨(Classical.choice inferInstance,AbsPiece.empty,fun _=>AbsPiece.empty)⟩
  have : Nonempty T := ⟨(Classical.choice inferInstance,AbsPiece.empty)⟩
  let fL (i : FormalActive m) (j : Fin r) : Q := (j,L i j,rep i j)
  let fR (p : FormalHelper m→AbsPiece G C) (i : Fin m×Bool) (j : Fin r) : T := (j,R p i j)
  let FL (i : FormalActive m) := (univ:Finset (Fin r)).image (fL i)
  let FR (p : FormalHelper m→AbsPiece G C) (i : Fin m×Bool) := (univ:Finset (Fin r)).image (fR p i)
  let RL (q:Q) := q.2.1
  let UL (q:Q) := tagPiece (RL q)
  let repl (q:Q) := q.2.2
  let RR (q:T) := q.2
  let UR (q:T) := tagPiece (RR q)
  have hcL (i) : (FL i).card=r := by
    unfold FL
    rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h)]
    simp
  have hcR (p) (i) : (FR p i).card=r := by
    unfold FR
    rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h)]
    simp
  have hcard : (tagPiece (pieceUnion univ S)).card+5*m*N+(tagPiece ban).card<r := by
    simpa [tagPiece_card] using hcount
  -- Supply unrestricted family bounds for invalid p using empty families.
  let FR' (p : FormalHelper m→AbsPiece G C) (i : Fin m×Bool) :=
    if (∀ h,repOK h (p h)) ∧ (∀ h j,h≠j→(p h).disj (p j)) then FR p i else ∅
  apply raw_two_phase_with_ban I S ban hS FL RL UL repl repOK FR' RR UR
  · intro i q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact hL i j
  · intro i q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    simpa [UL,RL,fL,tagPiece_card] using hLsize i j
  · intro i q hq q' hq' hne
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq'
    exact tagPiece_disj.mpr (hLdisj i j k (fun h => hne (congrArg (fL i) h)))
  · intro i
    rw [hcL]
    exact hcard
  · intro p hp hd i q hq
    have H := hq
    have hh : (∀ h,repOK h (p h)) ∧ (∀ h j,h≠j→(p h).disj (p j)) := ⟨hp,hd⟩
    simp only [FR',ite_eq_left hh] at H
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp H
    exact hR p hp hd i j
  · intro p i q hq
    by_cases h : (∀ h,repOK h (p h)) ∧ (∀ h j,h≠j→(p h).disj (p j))
    · have H := hq
      simp only [FR',ite_eq_left h] at H
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp H
      simpa [UR,RR,fR,tagPiece_card] using hRsize p h.1 h.2 i j
    · simp only [FR',ite_eq_right h,Finset.notMem_empty] at hq
  · intro p i q hq q' hq' hne
    by_cases h : (∀ h,repOK h (p h)) ∧ (∀ h j,h≠j→(p h).disj (p j))
    · have H := hq
      have H' := hq'
      simp only [FR',ite_eq_left h] at H H'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp H
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp H'
      exact tagPiece_disj.mpr (hRdisj p h.1 h.2 i j k (fun h => hne (congrArg (fR p i) h)))
    · simp only [FR',ite_eq_right h,Finset.notMem_empty] at hq
  · intro p hp hd i
    rw [show FR' p i=FR p i by have hh : (∀ h,repOK h (p h)) ∧ (∀ h j,h≠j→(p h).disj (p j)) := ⟨hp,hd⟩; simp only [FR',ite_eq_left hh],hcR]
    exact hcard

end DenseCyclicSums
