module
public import problems.dense_cyclic_sums.lean.CoreRotation

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem AbsPiece.disj_symm {A B : AbsPiece G G} (h : A.disj B) : B.disj A :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem AbsPiece.disj_cup_left {A B C : AbsPiece G G} :
    (A.cup B).disj C ↔ A.disj C ∧ B.disj C := by
  simp only [AbsPiece.cup,AbsPiece.disj,Finset.disjoint_union_left]
  tauto

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem AbsPiece.disj_cup_right {A B C : AbsPiece G G} :
    A.disj (B.cup C) ↔ A.disj B ∧ A.disj C := by
  simp only [AbsPiece.cup,AbsPiece.disj,Finset.disjoint_union_right]
  tauto

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem AbsPiece.disj_empty_left {A : AbsPiece G G} :
    (AbsPiece.empty : AbsPiece G G).disj A := by simp [AbsPiece.empty,AbsPiece.disj]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem AbsPiece.disj_empty_right {A : AbsPiece G G} :
    A.disj AbsPiece.empty := by simp [AbsPiece.empty,AbsPiece.disj]

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem AbsPiece.cup_empty_right (A : AbsPiece G G) :
    A.cup AbsPiece.empty=A := by cases A; simp [AbsPiece.cup,AbsPiece.empty]

omit [AddCommGroup G] [Fintype G] in
@[simp] theorem AbsPiece.cup_empty_left (A : AbsPiece G G) :
    AbsPiece.empty.cup A=A := by cases A; simp [AbsPiece.cup,AbsPiece.empty]

omit [AddCommGroup G] [Fintype G] in
theorem AbsPiece.cup_assoc (A B C : AbsPiece G G) :
    (A.cup B).cup C=A.cup (B.cup C) := by
  cases A; cases B; cases C; simp [AbsPiece.cup,Finset.union_assoc]

omit [AddCommGroup G] [Fintype G] in
theorem AbsPiece.cup_comm (A B : AbsPiece G G) : A.cup B=B.cup A := by
  cases A; cases B; simp [AbsPiece.cup,Finset.union_comm]

omit [AddCommGroup G] [Fintype G] in
theorem AbsPiece.cup_left_comm (A B C : AbsPiece G G) :
    A.cup (B.cup C)=B.cup (A.cup C) := by
  rw [← AbsPiece.cup_assoc,AbsPiece.cup_comm A B,AbsPiece.cup_assoc]

omit [AddCommGroup G] [Fintype G] in
theorem AbsPiece.cup_sub_left (A B : AbsPiece G G) : A.sub (A.cup B) :=
  ⟨Finset.subset_union_left,Finset.subset_union_left,Finset.subset_union_left⟩

omit [AddCommGroup G] [Fintype G] in
theorem AbsPiece.cup_sub_right (A B : AbsPiece G G) : B.sub (A.cup B) :=
  ⟨Finset.subset_union_right,Finset.subset_union_right,Finset.subset_union_right⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem AbsPiece.sub_trans {A B C : AbsPiece G G} (h : A.sub B) (h' : B.sub C) :
    A.sub C := ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem AbsPiece.disj_sub_right {A B C : AbsPiece G G} (h : A.disj C) (h' : B.sub C) :
    A.disj B := ⟨h.1.mono_right h'.1,h.2.1.mono_right h'.2.1,h.2.2.mono_right h'.2.2⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem AbsPiece.disj_sub_left {A B C : AbsPiece G G} (h : C.disj A) (h' : B.sub C) :
    B.disj A := AbsPiece.disj_symm (AbsPiece.disj_sub_right (AbsPiece.disj_symm h) h')

omit [AddCommGroup G] [Fintype G] in
theorem pieceSizeLE_cup {A B : AbsPiece G G} {a b : ℕ}
    (hA : PieceSizeLE A a) (hB : PieceSizeLE B b) : PieceSizeLE (A.cup B) (a+b) :=
  ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hA.1 hB.1),
  (Finset.card_union_le _ _).trans (Nat.add_le_add hA.2.1 hB.2.1),
  (Finset.card_union_le _ _).trans (Nat.add_le_add hA.2.2 hB.2.2)⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem PieceSizeLE.mono {A : AbsPiece G G} {a b : ℕ} (hA : PieceSizeLE A a) (hab : a≤b) :
    PieceSizeLE A b := ⟨hA.1.trans hab,hA.2.1.trans hab,hA.2.2.trans hab⟩

omit [Fintype G] in
theorem CoreSwitch.helper_size {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {B P Q : AbsPiece G G} (S : CoreSwitch X Y Z F B P Q) : PieceSizeLE S.helper 3 :=
  ⟨S.sizeX,S.sizeY,S.sizeZ⟩

def CoreHasPerfect (X Y Z : Finset G) (F : Finset (CoreEdge G)) (P : AbsPiece G G) : Prop :=
  ∃ M, CorePerfect X Y Z F P M

omit [Fintype G] in
theorem core_has_empty (X Y Z : Finset G) (F : Finset (CoreEdge G)) :
    CoreHasPerfect X Y Z F AbsPiece.empty := by
  refine ⟨∅,?_,?_,?_⟩
  · constructor <;> simp
  · simp [edgePiece,AbsPiece.empty]
  · simp

omit [Fintype G] in
theorem CoreHasPerfect.cup {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    {A B : AbsPiece G G} (hA : CoreHasPerfect X Y Z F A)
    (hB : CoreHasPerfect X Y Z F B) (h : A.disj B) :
    CoreHasPerfect X Y Z F (A.cup B) := by
  obtain ⟨M,hM⟩ := hA
  obtain ⟨N,hN⟩ := hB
  exact ⟨M∪N,core_perfect_union hM hN h⟩

end DenseCyclicSums
