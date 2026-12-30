module
public import problems.dense_cyclic_sums.lean.FormalReplacements
public import problems.dense_cyclic_sums.lean.DisjointGreedy

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [DecidableEq G] [DecidableEq C]

abbrev AbsVertex (G C : Type*) := C ⊕ (G ⊕ G)

def tagPiece (P : AbsPiece G C) : Finset (AbsVertex G C) :=
  P.x.image Sum.inl ∪ P.y.image (fun y => Sum.inr (Sum.inl y)) ∪
    P.z.image (fun z => Sum.inr (Sum.inr z))

@[simp] theorem mem_tagX (P : AbsPiece G C) (x : C) :
    Sum.inl x ∈ tagPiece P ↔ x∈P.x := by simp [tagPiece]

@[simp] theorem mem_tagY (P : AbsPiece G C) (y : G) :
    Sum.inr (Sum.inl y) ∈ tagPiece P ↔ y∈P.y := by simp [tagPiece]

@[simp] theorem mem_tagZ (P : AbsPiece G C) (z : G) :
    Sum.inr (Sum.inr z) ∈ tagPiece P ↔ z∈P.z := by simp [tagPiece]

theorem tagPiece_sub {P Q : AbsPiece G C} :
    tagPiece P ⊆ tagPiece Q ↔ P.sub Q := by
  constructor
  · intro h
    exact ⟨fun x hx => (mem_tagX Q x).mp (h ((mem_tagX P x).mpr hx)),
      fun y hy => (mem_tagY Q y).mp (h ((mem_tagY P y).mpr hy)),
      fun z hz => (mem_tagZ Q z).mp (h ((mem_tagZ P z).mpr hz))⟩
  · rintro ⟨hx,hy,hz⟩ v hv
    rcases v with x|v
    · exact (mem_tagX Q x).mpr (hx ((mem_tagX P x).mp hv))
    · rcases v with y|z
      · exact (mem_tagY Q y).mpr (hy ((mem_tagY P y).mp hv))
      · exact (mem_tagZ Q z).mpr (hz ((mem_tagZ P z).mp hv))

theorem tagPiece_disj {P Q : AbsPiece G C} :
    Disjoint (tagPiece P) (tagPiece Q) ↔ P.disj Q := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨Finset.disjoint_left.mpr (fun x hx hx' =>
      h ((mem_tagX P x).mpr hx) ((mem_tagX Q x).mpr hx')),
      Finset.disjoint_left.mpr (fun y hy hy' =>
      h ((mem_tagY P y).mpr hy) ((mem_tagY Q y).mpr hy')),
      Finset.disjoint_left.mpr (fun z hz hz' =>
      h ((mem_tagZ P z).mpr hz) ((mem_tagZ Q z).mpr hz'))⟩
  · rintro ⟨hx,hy,hz⟩ v hv hv'
    rcases v with x|v
    · exact Finset.disjoint_left.mp hx ((mem_tagX P x).mp hv) ((mem_tagX Q x).mp hv')
    · rcases v with y|z
      · exact Finset.disjoint_left.mp hy ((mem_tagY P y).mp hv) ((mem_tagY Q y).mp hv')
      · exact Finset.disjoint_left.mp hz ((mem_tagZ P z).mp hv) ((mem_tagZ Q z).mp hv')

omit [DecidableEq G] [DecidableEq C] in
theorem piece_sub_trans {P Q R : AbsPiece G C} (hPQ : P.sub Q) (hQR : Q.sub R) : P.sub R :=
  ⟨hPQ.1.trans hQR.1,hPQ.2.1.trans hQR.2.1,hPQ.2.2.trans hQR.2.2⟩

theorem piece_sub_disj {P Q : AbsPiece G C} {S T : Finset (AbsVertex G C)}
    (hP : tagPiece P⊆S) (hQ : tagPiece Q⊆T) (hD : Disjoint S T) : P.disj Q := by
  apply tagPiece_disj.mp
  exact Disjoint.mono hP hQ hD

variable {A : Type*} [DecidableEq A]

omit [DecidableEq A] in
theorem tag_pieceUnion (s : Finset A) (P : A→AbsPiece G C) :
    tagPiece (pieceUnion s P) = s.biUnion (fun i => tagPiece (P i)) := by
  ext v
  rcases v with x|v
  · simp [pieceUnion]
  · rcases v with y|z <;> simp [pieceUnion]

omit [DecidableEq A] in
theorem tag_pieceUnion_member {s : Finset A} {P : A→AbsPiece G C} {i : A}
    (hi : i∈s) : tagPiece (P i)⊆tagPiece (pieceUnion s P) := by
  rw [tag_pieceUnion]
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨i,hi,hv⟩

omit [DecidableEq A] in
theorem pieceUnion_congr {s : Finset A} {P Q : A→AbsPiece G C}
    (h : ∀ i∈s,P i=Q i) : pieceUnion s P=pieceUnion s Q := by
  apply absPiece_ext <;> apply Finset.biUnion_congr rfl <;> intro i hi <;> rw [h i hi]

theorem activeReplacement_congr {m : ℕ} (i : FormalActive m)
    {P Q : FormalHelper m→AbsPiece G C}
    (h : ∀ j,helperActiveOwner j=i→P j=Q j) :
    activeReplacement P i=activeReplacement Q i := by
  unfold activeReplacement fiberPiece
  apply pieceUnion_congr
  intro j hj
  apply h j
  simpa [helperFiber] using hj

end DenseCyclicSums
