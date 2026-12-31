module
public import problems.dense_cyclic_sums.lean.ActualMarkedSelection
public import problems.dense_cyclic_sums.lean.MarkedTwoPhase
public import problems.dense_cyclic_sums.lean.NearFullRealization

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {G C A B : Type*} [DecidableEq G] [DecidableEq C] [Fintype A] [Fintype B]

theorem pieceUnion_sum_type (P : A→AbsPiece G C) (Q : B→AbsPiece G C) :
    pieceUnion univ (Sum.elim P Q)=(pieceUnion univ P).cup (pieceUnion univ Q) := by
  apply absPiece_ext <;> ext x <;> simp only [pieceUnion,AbsPiece.cup,Finset.mem_biUnion,
    Finset.mem_union,Finset.mem_univ,true_and] <;> constructor
  all_goals first
    | rintro ⟨i,hi⟩
      rcases i with i|i
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr ⟨i,hi⟩
    | rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨.inl i,hi⟩
      · exact ⟨.inr i,hi⟩

variable [Fintype G] [AddCommGroup G]

/-- The actual final marked-absorption step. The successful catalogue is fixed
before the uncovered occurrences are known. A separately enumerated external
piece of positive size chooses its 3t activated and 2t base objects; all their
physical enlarged supports are identified with balanced retained pairs. -/
theorem marked_budget_completion : MarkedBudgetCompletion := by
  intro G C _ _ _ _ _ ε α ellMin mMin I T U P Ctx S hsub hxy hxz hcharge hsize _hdisj
  classical
  apply balanced_marked_from_enumerated I Ctx.catalogue Ctx.representative S hsub hxy hxz hcharge
  intro m hm E
  let Cat := Ctx.catalogue
  let f := Ctx.representative
  let a : Fin (m+1)→G := fun i=>I.label (E.x i)
  let b := E.y
  let c : Fin (m+1)→G := fun i=> -E.z i
  let t := formalPotential (fun i=>a i+b i+c i)
  have hX : ∀ i,a i∈I.support := fun i=>mem_image_of_mem I.label (E.x_mem i)
  have hY : ∀ i,b i∈I.Y := E.y_mem
  have hZ : ∀ i,c i∈I.Z.image Neg.neg := fun i=>mem_image_of_mem Neg.neg (E.z_mem i)
  have hq : NeZero U.q := ⟨by have H := U.m_enlarge; omega⟩
  have hn : 0<Fintype.card G := Fintype.card_pos
  have hN : 54≤nearfullLocalSize := by decide
  have hbudget (F : SourceForm I.support I.Y (I.Z.image Neg.neg)) :
      (tagPiece (pieceUnion univ (externalPhysical E.x E.y E.z))).card+
      5*(m+1)*(2*nearfullLocalSize)<(Cat.s F).card := by
    rw [E.piece_eq,tagPiece_card]
    unfold templateVertexCount
    rw [← hxy,← hxz,hm]
    have ht : ((m+1:ℕ):ℝ)≤T.ξ*(Fintype.card G:ℝ) := hm ▸ hsize
    have H := template_retained_budget (β:=T.β) (ξ:=T.ξ) (N:=nearfullLocalSize)
      (t:=m+1) (n:=Fintype.card G) (by decide) ht hn T.ξ_budget
    have H' : ((3*(m+1)+5*(m+1)*(2*nearfullLocalSize):ℕ):ℝ)<(Cat.s F).card :=
      H.trans_le (by simpa only [div_mul_eq_mul_div] using Cat.many F)
    exact_mod_cast (show ((m+1+(m+1)+(m+1)+5*(m+1)*(2*nearfullLocalSize):ℕ):ℝ)<(Cat.s F).card by
      convert H' using 1; ring_nf)
  obtain ⟨L,R,hL,hR,hLL,hRR,hLR,hAbs⟩ := marked_two_phase_selection Cat I f a b c t E.x E.y E.z
    E.charge rfl hX hY hZ (fun i=>⟨E.x_mem i,rfl⟩) (fun _=>rfl) (fun _=>rfl)
    E.x_inj E.y_inj E.z_inj Ctx.repValid Subset.rfl (by simp [Finset.image_image]) hN hbudget
  let form : FormalActive (m+1) ⊕ (Fin (m+1)×Bool)→SourceForm I.support I.Y (I.Z.image Neg.neg) :=
    Sum.elim (fun i=>(L i).1) (fun i=>(R i).1)
  let index : FormalActive (m+1) ⊕ (Fin (m+1)×Bool)→Fin U.q :=
    Sum.elim (fun i=>(L i).2) (fun i=>(R i).2)
  let physical := Sum.elim (fun i=>Cat.actualPiece f (L i).1 (L i).2)
    (fun i=>Cat.actualPiece f (R i).1 (R i).2)
  have hgood : ∀ k,index k∈Cat.s (form k) := by
    intro k; rcases k with i|j
    · exact hL i
    · exact hR j
  refine ⟨⟨form,index,physical,hgood,?_,?_,?_⟩⟩
  · intro k l hne
    rcases k with i|i <;> rcases l with j|j
    · exact hLL i j (fun h=>hne (congrArg Sum.inl h))
    · exact hLR i j
    · exact (hLR j i).symm
    · exact hRR i j (fun h=>hne (congrArg Sum.inr h))
  · intro k
    rcases k with i|j
    · exact (Cat.lift_data I f (L i).1 (L i).2 (hL i) Ctx.repValid Subset.rfl
        (by simp [Finset.image_image])).2.2.2.1
    · exact (Cat.lift_data I f (R j).1 (R j).2 (hR j) Ctx.repValid Subset.rfl
        (by simp [Finset.image_image])).2.2.2.1
  · rw [← E.piece_eq]
    change AbsorbsPiece I (pieceUnion univ (Sum.elim (fun i=>Cat.actualPiece f (L i).1 (L i).2)
      (fun i=>Cat.actualPiece f (R i).1 (R i).2))) (pieceUnion univ (externalPhysical E.x E.y E.z))
    rw [pieceUnion_sum_type]
    exact hAbs

end DenseCyclicSums
