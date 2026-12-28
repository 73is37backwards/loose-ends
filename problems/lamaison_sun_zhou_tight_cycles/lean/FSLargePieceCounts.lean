module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeGroupCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCuts
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

/-- All pieces except auxiliary piece 5 consist of a single group. -/
def fsLargePieceGroup (P : FSLargePlan) (p : ℕ) : ℕ :=
  if p=0 then 4 else if p=1 then 0 else if p=2 ∨ p=4 then 5
  else if p=3 then (if P.reversed then 4 else 3)
  else if p=6 then 1 else if p=7 ∨ p=9 then 6
  else if p=8 then (if P.reversed then 3 else 4)
  else if p=10 then 2 else 3

theorem fsLarge_group_of_piece (P : FSLargePlan) {K N v : ℕ}
    (h : fsLPiece (P.orderData K N) P.d K N v≠5) :
    fsLGroup (P.orderData K N) P.d v =
      fsLargePieceGroup P (fsLPiece (P.orderData K N) P.d K N v) := by
  change P.piece N (fsLGroup (P.orderData K N) P.d v) _≠5 at h
  change fsLGroup (P.orderData K N) P.d v=fsLargePieceGroup P
    (P.piece N (fsLGroup (P.orderData K N) P.d v) _)
  unfold FSLargePlan.piece at h ⊢
  split_ifs at h ⊢ <;> simp_all [fsLargePieceGroup]

theorem fsLarge_same_piece_group (P : FSLargePlan) {K N v w : ℕ}
    (h : fsLPiece (P.orderData K N) P.d K N v=fsLPiece (P.orderData K N) P.d K N w)
    (h5 : fsLPiece (P.orderData K N) P.d K N v≠5) :
    fsLGroup (P.orderData K N) P.d v=fsLGroup (P.orderData K N) P.d w := by
  rw [fsLarge_group_of_piece P h5,fsLarge_group_of_piece P (h ▸ h5),h]

theorem fsLarge_piece_one_iff (P : FSLargePlan) {K N v : ℕ} :
    fsLPiece (P.orderData K N) P.d K N v=1 ↔ v%P.d<P.g1 := by
  constructor
  · intro h
    have H := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rw [h] at H
    exact (fsLarge_group_g1_iff P _).1 H
  · intro h
    have H : fsLGroup (P.orderData K N) P.d v=0 := (fsLarge_group_g1_iff P _).2 h
    exact fsLarge_piece_giant P H (by decide)

theorem fsLarge_piece_six_iff (P : FSLargePlan) {K N v : ℕ} :
    fsLPiece (P.orderData K N) P.d K N v=6 ↔ P.g1≤v%P.d ∧ v%P.d<P.g1+P.g2 := by
  constructor
  · intro h
    have H := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rw [h] at H
    exact (fsLarge_group_g2_iff P _).1 H
  · intro h
    have H : fsLGroup (P.orderData K N) P.d v=1 := (fsLarge_group_g2_iff P _).2 h
    exact fsLarge_piece_giant P H (by decide)

theorem fsLarge_piece_ten_iff (P : FSLargePlan) {K N v : ℕ} :
    fsLPiece (P.orderData K N) P.d K N v=10 ↔
      P.g1+P.g2≤v%P.d ∧ v%P.d<P.gsum := by
  constructor
  · intro h
    have H := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rw [h] at H
    exact (fsLarge_group_g3_iff P _).1 H
  · intro h
    have H : fsLGroup (P.orderData K N) P.d v=2 := (fsLarge_group_g3_iff P _).2 h
    exact fsLarge_piece_giant P H (by decide)

theorem fsLarge_piece_two_iff (P : FSLargePlan) {K N v : ℕ} (ht : 2≤P.t) :
    fsLPiece (P.orderData K N) P.d K N v=2 ↔
      v%P.d=P.activeClass (2*P.t) ∧ fsLevel K N 0 (v/P.d)<P.cut1 := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht; omega
  have hc := Nat.mod_lt v hd
  constructor
  · intro h
    have H := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rw [h] at H
    have HG : fsLGroup (P.orderData K N) P.d v=5 := H
    have HM := fsLarge_piece_M P ht HG (Or.inl rfl)
    rw [h] at HM
    simp only [ite_true] at HM
    have HL : fsLLevel (P.orderData K N) P.d K N v=fsLevel K N 0 (v/P.d) := by
      unfold fsLLevel
      rw [HG]
      rfl
    rw [HL] at HM
    refine ⟨(fsLarge_group_M1_iff P hc).1 HG,?_⟩
    split_ifs at HM <;> omega
  · rintro ⟨hclass,hlev⟩
    have HG : fsLGroup (P.orderData K N) P.d v=5 := (fsLarge_group_M1_iff P hc).2 hclass
    have HM := fsLarge_piece_M P ht HG (Or.inl rfl)
    have HL : fsLLevel (P.orderData K N) P.d K N v=fsLevel K N 0 (v/P.d) := by
      unfold fsLLevel
      rw [HG]
      rfl
    rw [HL,ite_eq_left (rfl : (5:ℕ)=5),ite_eq_left hlev] at HM
    exact HM

theorem fsLarge_piece_nine_iff (P : FSLargePlan) {K N v : ℕ} (ht : 2≤P.t) :
    fsLPiece (P.orderData K N) P.d K N v=9 ↔
      v%P.d=P.activeClass (2*P.t+1) ∧ P.cut2≤fsLevel K N 0 (v/P.d) := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht; omega
  have hc := Nat.mod_lt v hd
  constructor
  · intro h
    have H := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rw [h] at H
    have HG : fsLGroup (P.orderData K N) P.d v=6 := H
    have HM := fsLarge_piece_M P ht HG (Or.inr rfl)
    rw [h] at HM
    simp only [show (6:ℕ)≠5 by decide,ite_false] at HM
    have HL : fsLLevel (P.orderData K N) P.d K N v=fsLevel K N 0 (v/P.d) := by
      unfold fsLLevel
      rw [HG]
      rfl
    rw [HL] at HM
    refine ⟨(fsLarge_group_M2_iff P hc).1 HG,?_⟩
    split_ifs at HM <;> omega
  · rintro ⟨hclass,hlev⟩
    have HG : fsLGroup (P.orderData K N) P.d v=6 := (fsLarge_group_M2_iff P hc).2 hclass
    have HM := fsLarge_piece_M P ht HG (Or.inr rfl)
    have HL : fsLLevel (P.orderData K N) P.d K N v=fsLevel K N 0 (v/P.d) := by
      unfold fsLLevel
      rw [HG]
      rfl
    rw [HL,ite_eq_right (by decide : (6:ℕ)≠5),ite_eq_right (by omega : ¬fsLevel K N 0 (v/P.d)<P.cut2)] at HM
    exact HM

theorem fsLarge_piece_B_union (P : FSLargePlan) {K N v : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hrev : P.reversed=true) :
    (fsLPiece (P.orderData K N) P.d K N v=3 ∨ fsLPiece (P.orderData K N) P.d K N v=0) ↔
      fsLGroup (P.orderData K N) P.d v=4 := by
  constructor
  · intro H
    have HG := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rcases H with h|h <;> rw [h] at HG <;> simpa [fsLargePieceGroup,hrev] using HG
  · intro H
    rw [fsLarge_piece_B P ht hN H,hrev]
    split_ifs <;> first | contradiction | simp

theorem fsLarge_piece_H_union (P : FSLargePlan) {K N v : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hrev : P.reversed=true) :
    (fsLPiece (P.orderData K N) P.d K N v=8 ∨ fsLPiece (P.orderData K N) P.d K N v=11) ↔
      fsLGroup (P.orderData K N) P.d v=3 := by
  constructor
  · intro H
    have HG := fsLarge_group_of_piece P (K:=K) (N:=N) (v:=v) (by omega)
    rcases H with h|h <;> rw [h] at HG <;> simpa [fsLargePieceGroup,hrev] using HG
  · intro H
    rw [fsLarge_piece_H P ht hN H,hrev]
    split_ifs <;> first | contradiction | simp

theorem fsLarge_piece_one_count (P : FSLargePlan) {K N : ℕ} (hN : 0<N)
    (hKN : K<N) (hc : Nat.Coprime K N) (i : Fin (P.d*N)) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=1)).card=K*P.g1 := by
  have E : (edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=1)=
      fsResidueSet P.d K N i (range P.g1) := by
    ext x; simp [fsResidueSet,fsLarge_piece_one_iff]
  rw [E,fsResidueSet_card hN hKN hc i _ (by
    intro c hc
    have H := mem_range.mp hc
    unfold FSLargePlan.d FSLargePlan.gsum
    omega),card_range]

theorem fsLarge_piece_ten_count (P : FSLargePlan) {K N : ℕ} (hN : 0<N)
    (hKN : K<N) (hc : Nat.Coprime K N) (i : Fin (P.d*N)) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=10)).card=K*P.g3 := by
  have E : (edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=10)=
      fsResidueSet P.d K N i (Ico (P.g1+P.g2) P.gsum) := by
    ext x; simp [fsResidueSet,fsLarge_piece_ten_iff]
  rw [E,fsResidueSet_card hN hKN hc i _ (by
    intro c hc
    have H := (mem_Ico.mp hc).2
    unfold FSLargePlan.d
    omega),Nat.card_Ico]
  unfold FSLargePlan.gsum
  rw [show P.g1+P.g2+P.g3-(P.g1+P.g2)=P.g3 by omega]

theorem fsLarge_piece_two_count (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t) (hKN : K<N)
    (i : Fin (P.d*N)) (hi : i.val<P.d) (hic : i.val<P.activeClass (2*P.t)) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=2)).card=
      ((range K).filter (fun q=>fsLevel K N 0 q<P.cut1)).card := by
  have E : (edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=2)=
      (edge (P.d*K) i).filter (fun x=>x.val%P.d=P.activeClass (2*P.t) ∧ fsLevel K N 0 (x.val/P.d)<P.cut1) := by
    ext x; simp [fsLarge_piece_two_iff P ht]
  rw [E]
  exact fs_late_class_prefix hKN (fsLarge_active_bound P (by omega)) i hi hic

theorem fsLarge_piece_nine_count (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t) (hKN : K<N)
    (i : Fin (P.d*N)) (hi : i.val<P.d) (hic : i.val<P.activeClass (2*P.t+1)) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=9)).card=
      ((range K).filter (fun q=>P.cut2≤fsLevel K N 0 q)).card := by
  have E : (edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=9)=
      (edge (P.d*K) i).filter (fun x=>x.val%P.d=P.activeClass (2*P.t+1) ∧ P.cut2≤fsLevel K N 0 (x.val/P.d)) := by
    ext x; simp [fsLarge_piece_nine_iff P ht]
  rw [E]
  exact fs_late_class_suffix hKN (fsLarge_active_bound P (by omega)) i hi hic

end LSZTightCycles.GeneralCycle
