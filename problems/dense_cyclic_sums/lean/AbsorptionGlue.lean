module
public import problems.dense_cyclic_sums.lean.Basic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [Add G]

/-- The three actual vertex classes of a finite edge set. -/
structure AbsPiece (G C : Type*) where
  x : Finset C
  y : Finset G
  z : Finset G

def AbsPiece.empty : AbsPiece G C := ⟨∅,∅,∅⟩

def AbsPiece.cup (P Q : AbsPiece G C) : AbsPiece G C :=
  ⟨P.x∪Q.x,P.y∪Q.y,P.z∪Q.z⟩

def AbsPiece.diff (P Q : AbsPiece G C) : AbsPiece G C :=
  ⟨P.x\Q.x,P.y\Q.y,P.z\Q.z⟩

def AbsPiece.sub (P Q : AbsPiece G C) : Prop :=
  P.x⊆Q.x ∧ P.y⊆Q.y ∧ P.z⊆Q.z

def AbsPiece.disj (P Q : AbsPiece G C) : Prop :=
  Disjoint P.x Q.x ∧ Disjoint P.y Q.y ∧ Disjoint P.z Q.z

def edgePiece (M : Finset (Edge G C)) : AbsPiece G C :=
  ⟨M.image Prod.fst,M.image (fun e => e.2.1),M.image (fun e => e.2.2)⟩

/-- A perfect matching on a piece uses actual edges of I, with all three
projections exactly covering the specified vertex sets. -/
def PerfectOn (I : DenseInstance G C) (P : AbsPiece G C) (M : Finset (Edge G C)) : Prop :=
  M⊆I.edges ∧ IsMatching M ∧ edgePiece M=P

def AbsorbsPiece (I : DenseInstance G C) (P S : AbsPiece G C) : Prop :=
  P.disj S ∧ (∃ M, PerfectOn I P M) ∧ (∃ M, PerfectOn I (P.cup S) M)

omit [Add G] in
@[simp] theorem edgePiece_union (M N : Finset (Edge G C)) :
    edgePiece (M∪N) = (edgePiece M).cup (edgePiece N) := by
  simp [edgePiece,AbsPiece.cup,Finset.image_union]

omit [Add G] in
theorem matching_union_disj {M N : Finset (Edge G C)}
    (hM : IsMatching M) (hN : IsMatching N)
    (h : (edgePiece M).disj (edgePiece N)) : IsMatching (M∪N) := by
  obtain ⟨hx,hy,hz⟩ := h
  constructor
  · intro a ha b hb heq
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact hM.injX a ha b hb heq
    · exfalso
      exact (Finset.disjoint_left.mp hx) (Finset.mem_image_of_mem _ ha)
        (heq ▸ Finset.mem_image_of_mem _ hb)
    · exfalso
      exact (Finset.disjoint_left.mp hx) (Finset.mem_image_of_mem _ hb)
        (heq ▸ Finset.mem_image_of_mem _ ha)
    · exact hN.injX a ha b hb heq
  · intro a ha b hb heq
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact hM.injY a ha b hb heq
    · exfalso
      exact (Finset.disjoint_left.mp hy) (Finset.mem_image_of_mem _ ha)
        (heq ▸ Finset.mem_image_of_mem _ hb)
    · exfalso
      exact (Finset.disjoint_left.mp hy) (Finset.mem_image_of_mem _ hb)
        (heq ▸ Finset.mem_image_of_mem _ ha)
    · exact hN.injY a ha b hb heq
  · intro a ha b hb heq
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact hM.injZ a ha b hb heq
    · exfalso
      exact (Finset.disjoint_left.mp hz) (Finset.mem_image_of_mem _ ha)
        (heq ▸ Finset.mem_image_of_mem _ hb)
    · exfalso
      exact (Finset.disjoint_left.mp hz) (Finset.mem_image_of_mem _ hb)
        (heq ▸ Finset.mem_image_of_mem _ ha)
    · exact hN.injZ a ha b hb heq

theorem perfect_union_disj {I : DenseInstance G C} {P Q : AbsPiece G C}
    {M N : Finset (Edge G C)} (hM : PerfectOn I P M) (hN : PerfectOn I Q N)
    (h : P.disj Q) : PerfectOn I (P.cup Q) (M∪N) := by
  obtain ⟨hMe,hMm,hMp⟩ := hM
  obtain ⟨hNe,hNm,hNp⟩ := hN
  refine ⟨Finset.union_subset hMe hNe, matching_union_disj hMm hNm ?_, ?_⟩
  · rwa [hMp,hNp]
  · rw [edgePiece_union,hMp,hNp]

variable {ι : Type*} [DecidableEq ι]

def pieceUnion (s : Finset ι) (P : ι → AbsPiece G C) : AbsPiece G C :=
  ⟨s.biUnion (fun i => (P i).x),s.biUnion (fun i => (P i).y),s.biUnion (fun i => (P i).z)⟩

omit [Add G] [DecidableEq ι] in
@[simp] theorem pieceUnion_empty (P : ι → AbsPiece G C) :
    pieceUnion ∅ P = AbsPiece.empty := by simp [pieceUnion,AbsPiece.empty]

omit [Add G] in
@[simp] theorem pieceUnion_insert (s : Finset ι) (P : ι → AbsPiece G C) (i : ι) :
    pieceUnion (insert i s) P = (P i).cup (pieceUnion s P) := by
  simp [pieceUnion,AbsPiece.cup,Finset.biUnion_insert]

omit [Add G] [DecidableEq ι] in
theorem piece_disj_union (P : AbsPiece G C) (s : Finset ι) (Q : ι → AbsPiece G C)
    (h : ∀ i∈s, P.disj (Q i)) : P.disj (pieceUnion s Q) := by
  refine ⟨?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.disjoint_left.mp (h i hi).1 hx hxi
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.disjoint_left.mp (h i hi).2.1 hx hxi
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.disjoint_left.mp (h i hi).2.2 hx hxi

theorem perfect_pieceUnion (I : DenseInstance G C) (s : Finset ι) (P : ι → AbsPiece G C)
    (hD : ∀ i∈s, ∀ j∈s, i≠j → (P i).disj (P j))
    (hP : ∀ i∈s, ∃ M, PerfectOn I (P i) M) :
    ∃ M, PerfectOn I (pieceUnion s P) M := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨∅,?_,?_,?_⟩
      · exact Finset.empty_subset _
      · constructor <;> simp
      · simp [edgePiece,AbsPiece.empty]
  | @insert i s hi ih =>
      obtain ⟨M,hM⟩ := hP i (Finset.mem_insert_self _ _)
      obtain ⟨N,hN⟩ := ih
        (fun a ha b hb hab => hD a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
        (fun a ha => hP a (Finset.mem_insert_of_mem ha))
      have h := piece_disj_union (P i) s P
        (fun j hj => hD i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun he => hi (he.symm ▸ hj)))
      exact ⟨M∪N, by rw [pieceUnion_insert]; exact perfect_union_disj hM hN h⟩

end DenseCyclicSums
