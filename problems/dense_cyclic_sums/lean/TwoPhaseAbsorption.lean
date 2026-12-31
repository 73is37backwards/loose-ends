module
public import problems.dense_cyclic_sums.lean.TaggedPieces

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C Q T : Type*} [DecidableEq G] [DecidableEq C]
  [DecidableEq Q] [DecidableEq T] [Nonempty Q] [Nonempty T] [Add G]

/-- First-stage candidate data. The local matching witnesses are actual
finite matchings in the original clone instance, and the replacement map
contains separate physical pieces for separate formal helper identities. -/
structure ActivatedCandidate (I : DenseInstance G C) {m : ℕ}
    (i : FormalActive m) (S : AbsPiece G C)
    (R : AbsPiece G C) (U : Finset (AbsVertex G C))
    (p : FormalHelper m → AbsPiece G C)
    (repOK : FormalHelper m → AbsPiece G C → Prop) : Prop where
  inside : tagPiece R ⊆ U
  pairInside : ∀ h, helperActiveOwner h = i → (p h).sub R
  pairDisjoint : ∀ h j,helperActiveOwner h = i → helperActiveOwner j = i → h ≠ j → (p h).disj (p j)
  pairOK : ∀ h,helperActiveOwner h = i → repOK h (p h)
  baseMatching : ∃ M, PerfectOn I R M
  altMatching : ∃ M, PerfectOn I ((R.diff (activeReplacement p i)).cup S) M

/-- Second-stage candidate data after all physical replacement pieces are
already fixed by the first-stage choices. -/
structure BaseCandidate (I : DenseInstance G C) {m : ℕ}
    (i : Fin m×Bool) (R : AbsPiece G C) (U : Finset (AbsVertex G C))
    (p : FormalHelper m → AbsPiece G C) : Prop where
  inside : tagPiece R ⊆ U
  baseMatching : ∃ M, PerfectOn I R M
  altMatching : ∃ M, PerfectOn I (R.cup (baseReplacement p i)) M

omit [DecidableEq Q] [DecidableEq T] [Nonempty Q] [Nonempty T] [Add G] in
theorem activeReplacement_sub {m : ℕ} (p : FormalHelper m → AbsPiece G C)
    (i : FormalActive m) (R : AbsPiece G C)
    (h : ∀ j,helperActiveOwner j = i → (p j).sub R) :
    (activeReplacement p i).sub R := by
  apply tagPiece_sub.mp
  unfold activeReplacement fiberPiece
  rw [tag_pieceUnion]
  intro v hv
  obtain ⟨j,hj,hv'⟩ := Finset.mem_biUnion.mp hv
  have H := tagPiece_sub.mpr (h j (by simpa [helperFiber] using hj))
  exact H hv'

/-- Two-phase selection and actual assembly. There are exactly 3m activated
objects and 2m base objects. The local candidate cardinal bounds are the
explicit hypotheses consumed by the greedy proof, not an absorber premise.
The chosen enlarged supports remain exposed for the partner-pair balancing
stage of §7.2. -/
theorem two_phase_absorption (I : DenseInstance G C) {m N : ℕ}
    (S : FormalActive m → AbsPiece G C)
    (hS : ∀ i j,i ≠ j → (S i).disj (S j))
    (FL : FormalActive m → Finset Q)
    (RL : Q → AbsPiece G C) (UL : Q → Finset (AbsVertex G C))
    (rep : Q → FormalHelper m → AbsPiece G C)
    (repOK : FormalHelper m → AbsPiece G C → Prop)
    (FR : (FormalHelper m → AbsPiece G C) → (Fin m×Bool) → Finset T)
    (RR : T → AbsPiece G C) (UR : T → Finset (AbsVertex G C))
    (hL : ∀ i q,q ∈ FL i  →
      ActivatedCandidate I i (S i) (RL q) (UL q) (rep q) repOK)
    (hLSize : ∀ i q,q ∈ FL i → (UL q).card ≤ N)
    (hLDisj : ∀ i q r,q ∈ FL i → r ∈ FL i → q ≠ r → Disjoint (UL q) (UL r))
    (hLCard : ∀ i,(tagPiece (pieceUnion Finset.univ S)).card+5*m*N<(FL i).card)
    (hR : ∀ p : FormalHelper m → AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h ≠ j → (p h).disj (p j)) →
      ∀ i q,q ∈ FR p i  →  BaseCandidate I i (RR q) (UR q) p)
    (hRSize : ∀ p i q,q ∈ FR p i → (UR q).card ≤ N)
    (hRDisj : ∀ p i q r,q ∈ FR p i → r ∈ FR p i → q ≠ r → Disjoint (UR q) (UR r))
    (hRCard : ∀ p : FormalHelper m → AbsPiece G C,
      (∀ h,repOK h (p h)) → (∀ h j,h ≠ j → (p h).disj (p j)) → ∀ i,
      (tagPiece (pieceUnion Finset.univ S)).card+5*m*N<(FR p i).card) :
    ∃ (fL : FormalActive m → Q) (p : FormalHelper m → AbsPiece G C) (fR : Fin m×Bool → T),
      (∀ i,fL i ∈ FL i) ∧ (∀ i,fR i ∈ FR p i) ∧
      (∀ h,p h=rep (fL (helperActiveOwner h)) h) ∧
      (∀ i j,i ≠ j → Disjoint (UL (fL i)) (UL (fL j))) ∧
      (∀ i j,i ≠ j → Disjoint (UR (fR i)) (UR (fR j))) ∧
      (∀ i j,Disjoint (UL (fL i)) (UR (fR j))) ∧
      (∀ i,Disjoint (UL (fL i)) (tagPiece (pieceUnion Finset.univ S))) ∧
      (∀ i,Disjoint (UR (fR i)) (tagPiece (pieceUnion Finset.univ S))) ∧
      AbsorbsPiece I
        ((pieceUnion Finset.univ (fun i => RL (fL i))).cup
          (pieceUnion Finset.univ (fun i => RR (fR i))))
        (pieceUnion Finset.univ S) := by
  classical
  let ban := tagPiece (pieceUnion Finset.univ S)
  have hcL : (Finset.univ : Finset (FormalActive m)).card=3*m := by
    simp [FormalActive]; omega
  have hcR : (Finset.univ : Finset (Fin m×Bool)).card=2*m := by simp; omega
  obtain ⟨fL,hfL,hfLA,hfLD⟩ :=
    disjoint_indexed_choice (Finset.univ : Finset (FormalActive m)) FL UL ban N
      (fun i _ q hq => hLSize i q hq)
      (fun i _ q hq r hr hne => hLDisj i q r hq hr hne)
      (fun i _ => by
        rw [hcL]
        have hm : 3*m*N ≤ 5*m*N := by gcongr; omega
        exact lt_of_le_of_lt (Nat.add_le_add_left hm ban.card) (hLCard i))
  have hl i : fL i ∈ FL i := hfL i (Finset.mem_univ _)
  have hla i : Disjoint (UL (fL i)) ban := hfLA i (Finset.mem_univ _)
  have hld i j h : Disjoint (UL (fL i)) (UL (fL j)) :=
    hfLD i (Finset.mem_univ _) j (Finset.mem_univ _) h
  let p := fun h => rep (fL (helperActiveOwner h)) h
  have hpOK : ∀ h,repOK h (p h) := by
    intro h
    exact (hL _ _ (hl _)).pairOK h rfl
  have hpSub : ∀ h, (p h).sub (RL (fL (helperActiveOwner h))) := by
    intro h
    exact (hL _ _ (hl _)).pairInside h rfl
  have hpD : ∀ h j,h ≠ j → (p h).disj (p j) := by
    intro h j hne
    by_cases howner : helperActiveOwner h=helperActiveOwner j
    · have H := (hL (helperActiveOwner h) (fL (helperActiveOwner h)) (hl _)).pairDisjoint
        h j rfl howner.symm hne
      unfold p
      rwa [← howner]
    · apply piece_sub_disj
      · exact (tagPiece_sub.mpr (hpSub h)).trans (hL _ _ (hl _)).inside
      · exact (tagPiece_sub.mpr (hpSub j)).trans (hL _ _ (hl _)).inside
      · exact hld _ _ howner
  let old := Finset.univ.biUnion (fun i => UL (fL i))
  have hold : old.card ≤ 3*m*N := by
    calc
      _  ≤  ∑ i : FormalActive m,(UL (fL i)).card := Finset.card_biUnion_le
      _  ≤  ∑ _i : FormalActive m,N := Finset.sum_le_sum (fun i _ => hLSize i _ (hl i))
      _ = 3*m*N := by simp [hcL]
  have hbudget : (ban∪old).card+2*m*N ≤ ban.card+5*m*N := by
    have H := Finset.card_union_le ban old
    have he : 3*m*N+2*m*N=5*m*N := by ring
    omega
  obtain ⟨fR,hfR,hfRA,hfRD⟩ :=
    disjoint_indexed_choice (Finset.univ : Finset (Fin m×Bool)) (FR p) UR (ban∪old) N
      (fun i _ q hq => hRSize p i q hq)
      (fun i _ q hq r hr hne => hRDisj p i q r hq hr hne)
      (fun i _ => by rw [hcR]; exact lt_of_le_of_lt hbudget (hRCard p hpOK hpD i))
  have hr i : fR i ∈ FR p i := hfR i (Finset.mem_univ _)
  have hra i : Disjoint (UR (fR i)) ban :=
    (Finset.disjoint_union_right.mp (hfRA i (Finset.mem_univ _))).1
  have hro i : Disjoint (UR (fR i)) old :=
    (Finset.disjoint_union_right.mp (hfRA i (Finset.mem_univ _))).2
  have hrd i j h : Disjoint (UR (fR i)) (UR (fR j)) :=
    hfRD i (Finset.mem_univ _) j (Finset.mem_univ _) h
  have hlr i j : Disjoint (UL (fL i)) (UR (fR j)) := by
    have hh : UL (fL i) ⊆ old := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
    exact (Disjoint.mono_right hh (hro j)).symm
  have hLI i : tagPiece (RL (fL i)) ⊆ UL (fL i) := (hL _ _ (hl i)).inside
  have hRI i : tagPiece (RR (fR i)) ⊆ UR (fR i) := (hR p hpOK hpD _ _ (hr i)).inside
  have hSsub i : tagPiece (S i) ⊆ ban := tag_pieceUnion_member (Finset.mem_univ i)
  have hW i : (activeReplacement p i).sub (RL (fL i)) := by
    apply activeReplacement_sub
    intro j hj
    have H := hpSub j
    rwa [hj] at H
  have heq i : activeReplacement p i=activeReplacement (rep (fL i)) i :=
    activeReplacement_congr i (fun j hj => by simp [p,hj])
  have hRdisj := (formal_replacements_disjoint p hpD).2
  refine ⟨fL,p,fR,hl,hr,(fun h=>rfl),hld,hrd,hlr,hla,hra,?_⟩
  apply absorb_by_replacement_gluing I Finset.univ Finset.univ
    (fun i => RL (fL i)) (activeReplacement p) S (fun j => RR (fR j)) (baseReplacement p)
  · intro i _ j _ h
    exact piece_sub_disj (hLI i) (hLI j) (hld i j h)
  · intro i _ j _ h
    exact piece_sub_disj (hRI i) (hRI j) (hrd i j h)
  · intro i _ j _
    exact piece_sub_disj (hLI i) (hRI j) (hlr i j)
  · intro i _
    exact hW i
  · intro i _ j _ h
    exact hRdisj i j h
  · exact formal_replacements_same p
  · intro i _ j _ h
    exact hS i j h
  · intro i _ j _
    exact piece_sub_disj (hSsub i) (hLI j) (hla j).symm
  · intro i _ j _
    exact piece_sub_disj (hSsub i) (hRI j) (hra j).symm
  · intro i _
    exact (hL i _ (hl i)).baseMatching
  · intro i _
    exact (hR p hpOK hpD i _ (hr i)).baseMatching
  · intro i _
    rw [heq i]
    exact (hL i _ (hl i)).altMatching
  · intro i _
    exact (hR p hpOK hpD i _ (hr i)).altMatching

end DenseCyclicSums
