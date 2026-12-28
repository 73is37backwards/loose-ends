module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePieceCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeBounds
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

noncomputable def fsPieceCard (D : FSLargeOrderData) (d K N : ℕ)
    (E : Finset (Fin (d*N))) (p : ℕ) :=
  (E.filter (fun x=>fsLPiece D d K N x.val=p)).card

theorem fsLarge_piece_bound (P : FSLargePlan) (K N v : ℕ) :
    fsLPiece (P.orderData K N) P.d K N v≤11 := by
  change P.piece N _ _≤11
  unfold FSLargePlan.piece
  split_ifs <;> omega

theorem fsLowerPiece_zero (D : FSLargeOrderData) (d K N : ℕ) (E : Finset (Fin (d*N))) :
    (fsLowerPiece D d K N E 0).card=0 := by
  simp [fsLowerPiece]

theorem fsUpperPiece_eleven (P : FSLargePlan) (K N : ℕ) (E : Finset (Fin (P.d*N))) :
    (fsUpperPiece (P.orderData K N) P.d K N E 11).card=0 := by
  unfold fsUpperPiece
  have H : E.filter (fun x=>11<fsLPiece (P.orderData K N) P.d K N x.val)=∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨_,h⟩
    have := fsLarge_piece_bound P K N x.val
    omega
  rw [H,card_empty]

theorem fsLowerPiece_succ (D : FSLargeOrderData) (d K N : ℕ)
    (E : Finset (Fin (d*N))) (p : ℕ) :
    (fsLowerPiece D d K N E (p+1)).card=
      (fsLowerPiece D d K N E p).card+fsPieceCard D d K N E p := by
  let A := fsLowerPiece D d K N E p
  let B := E.filter (fun x=>fsLPiece D d K N x.val=p)
  have he : fsLowerPiece D d K N E (p+1)=A∪B := by
    ext x
    simp only [fsLowerPiece,A,B,mem_filter,mem_union]
    constructor
    · rintro ⟨hx,hp⟩
      by_cases h : fsLPiece D d K N x.val<p
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,by omega⟩
    · rintro (⟨hx,hp⟩|⟨hx,hp⟩) <;> exact ⟨hx,by omega⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have H := (mem_filter.mp hx).2
    have J := (mem_filter.mp hy).2
    omega
  rw [he,card_union_of_disjoint hd]
  rfl

theorem fsUpperPiece_pred (D : FSLargeOrderData) (d K N : ℕ)
    (E : Finset (Fin (d*N))) (p : ℕ) :
    (fsUpperPiece D d K N E p).card=
      (fsUpperPiece D d K N E (p+1)).card+fsPieceCard D d K N E (p+1) := by
  let A := fsUpperPiece D d K N E (p+1)
  let B := E.filter (fun x=>fsLPiece D d K N x.val=p+1)
  have he : fsUpperPiece D d K N E p=A∪B := by
    ext x
    simp only [fsUpperPiece,A,B,mem_filter,mem_union]
    constructor
    · rintro ⟨hx,hp⟩
      by_cases h : p+1<fsLPiece D d K N x.val
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,by omega⟩
    · rintro (⟨hx,hp⟩|⟨hx,hp⟩) <;> exact ⟨hx,by omega⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have H := (mem_filter.mp hx).2
    have J := (mem_filter.mp hy).2
    omega
  rw [he,card_union_of_disjoint hd]
  rfl

theorem fsLowerPiece_three (D : FSLargeOrderData) (d K N : ℕ)
    (E : Finset (Fin (d*N))) :
    (fsLowerPiece D d K N E 3).card=
      fsPieceCard D d K N E 0+fsPieceCard D d K N E 1+fsPieceCard D d K N E 2 := by
  rw [show (3:ℕ)=2+1 by decide,fsLowerPiece_succ,
    show (2:ℕ)=1+1 by decide,fsLowerPiece_succ,
    show (1:ℕ)=0+1 by decide,fsLowerPiece_succ,fsLowerPiece_zero,Nat.zero_add]

theorem fsLowerPiece_four (D : FSLargeOrderData) (d K N : ℕ)
    (E : Finset (Fin (d*N))) :
    (fsLowerPiece D d K N E 4).card=
      fsPieceCard D d K N E 0+fsPieceCard D d K N E 1+fsPieceCard D d K N E 2+
      fsPieceCard D d K N E 3 := by
  rw [show (4:ℕ)=3+1 by decide,fsLowerPiece_succ,fsLowerPiece_three]

theorem fsUpperPiece_ten (P : FSLargePlan) (K N : ℕ) (E : Finset (Fin (P.d*N))) :
    (fsUpperPiece (P.orderData K N) P.d K N E 10).card=
      fsPieceCard (P.orderData K N) P.d K N E 11 := by
  rw [fsUpperPiece_pred,show 10+1=11 by decide,fsUpperPiece_eleven,Nat.zero_add]

theorem fsUpperPiece_eight (P : FSLargePlan) (K N : ℕ) (E : Finset (Fin (P.d*N))) :
    (fsUpperPiece (P.orderData K N) P.d K N E 8).card=
      fsPieceCard (P.orderData K N) P.d K N E 9+
      fsPieceCard (P.orderData K N) P.d K N E 10+
      fsPieceCard (P.orderData K N) P.d K N E 11 := by
  rw [fsUpperPiece_pred,show 8+1=9 by decide,fsUpperPiece_pred,show 9+1=10 by decide,fsUpperPiece_ten]
  ring

theorem fsUpperPiece_seven (P : FSLargePlan) (K N : ℕ) (E : Finset (Fin (P.d*N))) :
    (fsUpperPiece (P.orderData K N) P.d K N E 7).card=
      fsPieceCard (P.orderData K N) P.d K N E 8+
      fsPieceCard (P.orderData K N) P.d K N E 9+
      fsPieceCard (P.orderData K N) P.d K N E 10+
      fsPieceCard (P.orderData K N) P.d K N E 11 := by
  rw [fsUpperPiece_pred,show 7+1=8 by decide,fsUpperPiece_eight]
  ring

theorem fsLarge_piece_B_union_count (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hKN : K<N) (hc : Nat.Coprime K N) (hrev : P.reversed=true)
    (i : Fin (P.d*N)) :
    fsPieceCard (P.orderData K N) P.d K N (edge (P.d*K) i) 0+
      fsPieceCard (P.orderData K N) P.d K N (edge (P.d*K) i) 3=K*P.t := by
  let E := edge (P.d*K) i
  let A := E.filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=0)
  let B := E.filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=3)
  have he : A∪B=E.filter (fun x=>P.group (x.val%P.d)=4) := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    have H := fsLarge_piece_B_union (K:=K) (v:=x.val) P ht hN hrev
    change _ ↔ x∈E ∧ fsLGroup (P.orderData K N) P.d x.val=4
    rw [←H]
    tauto
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have H := (mem_filter.mp hx).2
    have J := (mem_filter.mp hy).2
    omega
  change A.card+B.card=K*P.t
  rw [←card_union_of_disjoint hd,he]
  exact fsLarge_B_count P (by omega) hKN hc (by have := fsLarge_d_ge P ht; omega) i

theorem fsLarge_piece_H_union_count (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hKN : K<N) (hc : Nat.Coprime K N) (hrev : P.reversed=true)
    (i : Fin (P.d*N)) :
    fsPieceCard (P.orderData K N) P.d K N (edge (P.d*K) i) 8+
      fsPieceCard (P.orderData K N) P.d K N (edge (P.d*K) i) 11=K*P.t := by
  let E := edge (P.d*K) i
  let A := E.filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=8)
  let B := E.filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=11)
  have he : A∪B=E.filter (fun x=>P.group (x.val%P.d)=3) := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    have H := fsLarge_piece_H_union (K:=K) (v:=x.val) P ht hN hrev
    change _ ↔ x∈E ∧ fsLGroup (P.orderData K N) P.d x.val=3
    rw [←H]
    tauto
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have H := (mem_filter.mp hx).2
    have J := (mem_filter.mp hy).2
    omega
  change A.card+B.card=K*P.t
  rw [←card_union_of_disjoint hd,he]
  exact fsLarge_H_count P (by omega) hKN hc (by have := fsLarge_d_ge P ht; omega) i

end LSZTightCycles.GeneralCycle
