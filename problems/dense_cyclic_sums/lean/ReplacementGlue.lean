module
public import problems.dense_cyclic_sums.lean.AbsorptionGlue

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {V A B : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
/-- Pure set-theoretic transfer of the same disjoint collection of physical
replacement vertices from one formal matching to the other. The source §6.5
switches its pieces in exactly this way. -/
theorem replacement_repartition (s : Finset A) (t : Finset B)
    (L W S : A → Finset V) (R W' : B → Finset V)
    (hLL : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (L i) (L j))
    (hRR : ∀ i∈t, ∀ j∈t, i≠j → Disjoint (R i) (R j))
    (hLR : ∀ i∈s, ∀ j∈t, Disjoint (L i) (R j))
    (hW : ∀ i∈s, W i ⊆ L i)
    (hWW : ∀ i∈t, ∀ j∈t, i≠j → Disjoint (W' i) (W' j))
    (hSame : s.biUnion W = t.biUnion W')
    (hSS : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (S i) (S j))
    (hSL : ∀ i∈s, ∀ j∈s, Disjoint (S i) (L j))
    (hSR : ∀ i∈s, ∀ j∈t, Disjoint (S i) (R j)) :
    (∀ i∈s, ∀ j∈s, i≠j →
      Disjoint ((L i\W i)∪S i) ((L j\W j)∪S j)) ∧
    (∀ i∈t, ∀ j∈t, i≠j →
      Disjoint (R i∪W' i) (R j∪W' j)) ∧
    (∀ i∈s, ∀ j∈t, Disjoint ((L i\W i)∪S i) (R j∪W' j)) ∧
    (s.biUnion (fun i => (L i\W i)∪S i) ∪ t.biUnion (fun j => R j∪W' j) =
      (s.biUnion L ∪ t.biUnion R) ∪ s.biUnion S) := by
  have hw' : ∀ j∈t, ∀ x∈W' j, ∃ i∈s, x∈W i := by
    intro j hj x hx
    apply Finset.mem_biUnion.mp
    rw [hSame]
    exact Finset.mem_biUnion.mpr ⟨j,hj,hx⟩
  have hWR : ∀ i∈t, ∀ j∈t, Disjoint (W' i) (R j) := by
    intro i hi j hj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨k,hk,hxk⟩ := hw' i hi x hxi
    exact (Finset.disjoint_left.mp (hLR k hk j hj)) (hW k hk hxk) hxj
  have hSW : ∀ i∈s, ∀ j∈t, Disjoint (S i) (W' j) := by
    intro i hi j hj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨k,hk,hxk⟩ := hw' j hj x hxj
    exact (Finset.disjoint_left.mp (hSL i hi k hk)) hxi (hW k hk hxk)
  have hLW : ∀ i∈s, ∀ j∈t, Disjoint (L i\W i) (W' j) := by
    intro i hi j hj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨k,hk,hxk⟩ := hw' j hj x hxj
    have H := Finset.mem_sdiff.mp hxi
    by_cases h : i=k
    · subst k
      exact H.2 hxk
    · exact (Finset.disjoint_left.mp (hLL i hi k hk h)) H.1 (hW k hk hxk)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hx' with hx'|hx'
    · exact Finset.disjoint_left.mp (hLL i hi j hj hij)
        (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx').1
    · exact Finset.disjoint_left.mp (hSL j hj i hi) hx' (Finset.mem_sdiff.mp hx).1
    · exact Finset.disjoint_left.mp (hSL i hi j hj) hx (Finset.mem_sdiff.mp hx').1
    · exact Finset.disjoint_left.mp (hSS i hi j hj hij) hx hx'
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hx' with hx'|hx'
    · exact Finset.disjoint_left.mp (hRR i hi j hj hij) hx hx'
    · exact Finset.disjoint_left.mp (hWR j hj i hi) hx' hx
    · exact Finset.disjoint_left.mp (hWR i hi j hj) hx hx'
    · exact Finset.disjoint_left.mp (hWW i hi j hj hij) hx hx'
  · intro i hi j hj
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hx' with hx'|hx'
    · exact Finset.disjoint_left.mp (hLR i hi j hj) (Finset.mem_sdiff.mp hx).1 hx'
    · exact Finset.disjoint_left.mp (hLW i hi j hj) hx hx'
    · exact Finset.disjoint_left.mp (hSR i hi j hj) hx hx'
    · exact Finset.disjoint_left.mp (hSW i hi j hj) hx hx'
  · ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro (⟨i,hi,⟨hxi,_⟩|hxi⟩|⟨j,hj,hxj|hxj⟩)
      · exact Or.inl (Or.inl ⟨i,hi,hxi⟩)
      · exact Or.inr ⟨i,hi,hxi⟩
      · exact Or.inl (Or.inr ⟨j,hj,hxj⟩)
      · obtain ⟨i,hi,hxi⟩ := hw' j hj x hxj
        exact Or.inl (Or.inl ⟨i,hi,hW i hi hxi⟩)
    · rintro ((⟨i,hi,hxi⟩|⟨j,hj,hxj⟩)|⟨i,hi,hxi⟩)
      · by_cases hw : x∈W i
        · have hb : x∈t.biUnion W' := by
            rw [← hSame]
            exact Finset.mem_biUnion.mpr ⟨i,hi,hw⟩
          obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hb
          exact Or.inr ⟨j,hj,Or.inr hxj⟩
        · exact Or.inl ⟨i,hi,Or.inl ⟨hxi,hw⟩⟩
      · exact Or.inr ⟨j,hj,Or.inl hxj⟩
      · exact Or.inl ⟨i,hi,Or.inr hxi⟩

variable {G C : Type*} [DecidableEq G] [DecidableEq C]

omit [DecidableEq G] [DecidableEq C] in
theorem absPiece_ext {P Q : AbsPiece G C}
    (hx : P.x=Q.x) (hy : P.y=Q.y) (hz : P.z=Q.z) : P=Q := by
  cases P; cases Q; simp_all

theorem piece_disj_cup_left {P Q R : AbsPiece G C}
    (hP : P.disj R) (hQ : Q.disj R) : (P.cup Q).disj R := by
  exact ⟨Finset.disjoint_union_left.mpr ⟨hP.1,hQ.1⟩,
    Finset.disjoint_union_left.mpr ⟨hP.2.1,hQ.2.1⟩,
    Finset.disjoint_union_left.mpr ⟨hP.2.2,hQ.2.2⟩⟩

omit [DecidableEq G] [DecidableEq C] in
theorem piece_disj_symm {P Q : AbsPiece G C} (h : P.disj Q) : Q.disj P :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

omit [DecidableEq A] [DecidableEq B] in
theorem pieceUnion_cross_disjoint (s : Finset A) (t : Finset B)
    (P : A→AbsPiece G C) (Q : B→AbsPiece G C)
    (h : ∀ i∈s, ∀ j∈t, (P i).disj (Q j)) :
    (pieceUnion s P).disj (pieceUnion t Q) := by
  apply piece_disj_symm
  apply piece_disj_union
  intro i hi
  apply piece_disj_symm
  apply piece_disj_union
  exact h i hi

omit [DecidableEq B] in
/-- Coordinatewise version of transfer bookkeeping. -/
theorem piece_replacement_repartition (s : Finset A) (t : Finset B)
    (L W S : A→AbsPiece G C) (R W' : B→AbsPiece G C)
    (hLL : ∀ i∈s, ∀ j∈s, i≠j → (L i).disj (L j))
    (hRR : ∀ i∈t, ∀ j∈t, i≠j → (R i).disj (R j))
    (hLR : ∀ i∈s, ∀ j∈t, (L i).disj (R j))
    (hW : ∀ i∈s, (W i).sub (L i))
    (hWW : ∀ i∈t, ∀ j∈t, i≠j → (W' i).disj (W' j))
    (hSame : pieceUnion s W=pieceUnion t W')
    (hSS : ∀ i∈s, ∀ j∈s, i≠j → (S i).disj (S j))
    (hSL : ∀ i∈s, ∀ j∈s, (S i).disj (L j))
    (hSR : ∀ i∈s, ∀ j∈t, (S i).disj (R j)) :
    let L' := fun i => ((L i).diff (W i)).cup (S i)
    let R' := fun j => (R j).cup (W' j)
    (∀ i∈s,∀ j∈s,i≠j→(L' i).disj (L' j)) ∧
    (∀ i∈t,∀ j∈t,i≠j→(R' i).disj (R' j)) ∧
    (∀ i∈s,∀ j∈t,(L' i).disj (R' j)) ∧
    (pieceUnion s L').cup (pieceUnion t R') =
      ((pieceUnion s L).cup (pieceUnion t R)).cup (pieceUnion s S) := by
  dsimp only
  have Hx := replacement_repartition s t
    (fun i => (L i).x) (fun i => (W i).x) (fun i => (S i).x)
    (fun j => (R j).x) (fun j => (W' j).x)
    (fun i hi j hj hne => (hLL i hi j hj hne).1)
    (fun i hi j hj hne => (hRR i hi j hj hne).1)
    (fun i hi j hj => (hLR i hi j hj).1)
    (fun i hi => (hW i hi).1)
    (fun i hi j hj hne => (hWW i hi j hj hne).1)
    (congrArg AbsPiece.x hSame)
    (fun i hi j hj hne => (hSS i hi j hj hne).1)
    (fun i hi j hj => (hSL i hi j hj).1)
    (fun i hi j hj => (hSR i hi j hj).1)
  have Hy := replacement_repartition s t
    (fun i => (L i).y) (fun i => (W i).y) (fun i => (S i).y)
    (fun j => (R j).y) (fun j => (W' j).y)
    (fun i hi j hj hne => (hLL i hi j hj hne).2.1)
    (fun i hi j hj hne => (hRR i hi j hj hne).2.1)
    (fun i hi j hj => (hLR i hi j hj).2.1)
    (fun i hi => (hW i hi).2.1)
    (fun i hi j hj hne => (hWW i hi j hj hne).2.1)
    (congrArg AbsPiece.y hSame)
    (fun i hi j hj hne => (hSS i hi j hj hne).2.1)
    (fun i hi j hj => (hSL i hi j hj).2.1)
    (fun i hi j hj => (hSR i hi j hj).2.1)
  have Hz := replacement_repartition s t
    (fun i => (L i).z) (fun i => (W i).z) (fun i => (S i).z)
    (fun j => (R j).z) (fun j => (W' j).z)
    (fun i hi j hj hne => (hLL i hi j hj hne).2.2)
    (fun i hi j hj hne => (hRR i hi j hj hne).2.2)
    (fun i hi j hj => (hLR i hi j hj).2.2)
    (fun i hi => (hW i hi).2.2)
    (fun i hi j hj hne => (hWW i hi j hj hne).2.2)
    (congrArg AbsPiece.z hSame)
    (fun i hi j hj hne => (hSS i hi j hj hne).2.2)
    (fun i hi j hj => (hSL i hi j hj).2.2)
    (fun i hi j hj => (hSR i hi j hj).2.2)
  exact ⟨fun i hi j hj hne => ⟨Hx.1 i hi j hj hne,Hy.1 i hi j hj hne,Hz.1 i hi j hj hne⟩,
    fun i hi j hj hne => ⟨Hx.2.1 i hi j hj hne,Hy.2.1 i hi j hj hne,Hz.2.1 i hi j hj hne⟩,
    fun i hi j hj => ⟨Hx.2.2.1 i hi j hj,Hy.2.2.1 i hi j hj,Hz.2.2.1 i hi j hj⟩,
    absPiece_ext Hx.2.2.2 Hy.2.2.2 Hz.2.2.2⟩

/-- Source Lemma 6.5 matching assembly, for already chosen helper pieces and
physical replacement pairs. Every matching premise is a finite actual
matching on its own local piece, not an absorber-existence hypothesis. -/
theorem absorb_by_replacement_gluing [Add G] (I : DenseInstance G C)
    (s : Finset A) (t : Finset B)
    (L W S : A→AbsPiece G C) (R W' : B→AbsPiece G C)
    (hLL : ∀ i∈s, ∀ j∈s, i≠j → (L i).disj (L j))
    (hRR : ∀ i∈t, ∀ j∈t, i≠j → (R i).disj (R j))
    (hLR : ∀ i∈s, ∀ j∈t, (L i).disj (R j))
    (hW : ∀ i∈s, (W i).sub (L i))
    (hWW : ∀ i∈t, ∀ j∈t, i≠j → (W' i).disj (W' j))
    (hSame : pieceUnion s W=pieceUnion t W')
    (hSS : ∀ i∈s, ∀ j∈s, i≠j → (S i).disj (S j))
    (hSL : ∀ i∈s, ∀ j∈s, (S i).disj (L j))
    (hSR : ∀ i∈s, ∀ j∈t, (S i).disj (R j))
    (hML : ∀ i∈s, ∃ M, PerfectOn I (L i) M)
    (hMR : ∀ i∈t, ∃ M, PerfectOn I (R i) M)
    (hML' : ∀ i∈s, ∃ M, PerfectOn I (((L i).diff (W i)).cup (S i)) M)
    (hMR' : ∀ i∈t, ∃ M, PerfectOn I ((R i).cup (W' i)) M) :
    AbsorbsPiece I ((pieceUnion s L).cup (pieceUnion t R)) (pieceUnion s S) := by
  obtain ⟨ML,hML0⟩ := perfect_pieceUnion I s L hLL hML
  obtain ⟨MR,hMR0⟩ := perfect_pieceUnion I t R hRR hMR
  refine ⟨piece_disj_cup_left (piece_disj_symm (pieceUnion_cross_disjoint s s S L hSL))
    (piece_disj_symm (pieceUnion_cross_disjoint s t S R hSR)),
    ⟨ML∪MR,perfect_union_disj hML0 hMR0 (pieceUnion_cross_disjoint s t L R hLR)⟩,?_⟩
  obtain ⟨hLL',hRR',hLR',heq⟩ :=
    piece_replacement_repartition s t L W S R W' hLL hRR hLR hW hWW hSame hSS hSL hSR
  obtain ⟨ML',hML1⟩ := perfect_pieceUnion I s (fun i => ((L i).diff (W i)).cup (S i)) hLL' hML'
  obtain ⟨MR',hMR1⟩ := perfect_pieceUnion I t (fun j => (R j).cup (W' j)) hRR' hMR'
  refine ⟨ML'∪MR',?_⟩
  rw [← heq]
  exact perfect_union_disj hML1 hMR1 (pieceUnion_cross_disjoint s t _ _ hLR')

end DenseCyclicSums
