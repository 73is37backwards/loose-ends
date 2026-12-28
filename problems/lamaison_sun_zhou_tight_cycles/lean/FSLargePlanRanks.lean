module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePlan
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeDiagonal
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsLarge_level_at {K N s : ℕ} (hN : 1<N) (hc : Nat.Coprime K N) (hs : 1 ≤ s) (hsN : s ≤ N) :
    fsLevel K N 0 ((s*K)%N)=s-1 := by
  let _ : NeZero N := ⟨by omega⟩
  have he : fsLevelElt K N 0 ((s*K)%N)=((s-1 : ℕ) : ZMod N) := by
    unfold fsLevelElt
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_zero,sub_zero,mul_assoc,ZMod.coe_mul_inv_eq_one K hc,mul_one,
      Nat.cast_sub hs,Nat.cast_one]
  unfold fsLevel
  rw [he,ZMod.val_cast_of_lt (by omega)]

theorem fsLarge_extreme_iff (P : FSLargePlan) {K N v : ℕ} (ht : 2≤P.t) (hN : 3≤N)
    (_hg : fsLGroup (P.orderData K N) P.d v=3 ∨ fsLGroup (P.orderData K N) P.d v=4) :
    P.extreme N (fsLGroup (P.orderData K N) P.d v)
      (fsLLocal (P.orderData K N) P.d K N v) ↔
    fsLLevel (P.orderData K N) P.d K N v=N-1 ∨
    (fsLLevel (P.orderData K N) P.d K N v=N-2 ∧
      (if fsLGroup (P.orderData K N) P.d v=4 then P.activeIndex (v%P.d)-P.t else P.activeIndex (v%P.d))<P.t/2) := by
  let D := P.orderData K N
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hb : fsLRaw D P.d K N v<P.d*N := fsLRaw_lt hd (by omega)
  have hres : v%P.d<P.d := Nat.mod_lt _ hd
  have h_decode : (if fsLGroup D P.d v=4 then P.d*N-1-fsLLocal D P.d K N v else fsLLocal D P.d K N v)=
      fsLRaw D P.d K N v := by
    unfold fsLLocal
    have he : D.reflect (fsLGroup D P.d v)=decide (fsLGroup D P.d v=4) := rfl
    rw [he]
    by_cases H : fsLGroup D P.d v=4 <;> simp [H] ; omega
  change (P.extreme N (fsLGroup D P.d v) (fsLLocal D P.d K N v)) ↔ _
  unfold FSLargePlan.extreme
  dsimp only
  rw [h_decode,fsLRaw_div hd,fsLRaw_mod hd,show P.d-1-(P.d-1-v%P.d)=v%P.d by omega]

theorem fsLarge_piece_giant (P : FSLargePlan) {K N v g : ℕ}
    (hg : fsLGroup (P.orderData K N) P.d v=g) (h : g<3) :
    fsLPiece (P.orderData K N) P.d K N v=if g=0 then 1 else if g=1 then 6 else 10 := by
  change P.piece N (fsLGroup (P.orderData K N) P.d v) _=_
  rw [hg]
  interval_cases g <;> rfl

theorem fsLarge_piece_aux (P : FSLargePlan) {K N v : ℕ} (hg : 7≤fsLGroup (P.orderData K N) P.d v) :
    fsLPiece (P.orderData K N) P.d K N v=5 := by
  change P.piece N (fsLGroup (P.orderData K N) P.d v) _=5
  unfold FSLargePlan.piece
  split_ifs <;> omega

theorem fsLarge_piece_H (P : FSLargePlan) {K N v : ℕ} (ht : 2≤P.t) (hN : 3≤N)
    (hg : fsLGroup (P.orderData K N) P.d v=3) :
    fsLPiece (P.orderData K N) P.d K N v =
      if fsLLevel (P.orderData K N) P.d K N v=N-1 ∨
        (fsLLevel (P.orderData K N) P.d K N v=N-2 ∧ P.activeIndex (v%P.d)<P.t/2)
      then 11 else if P.reversed then 8 else 3 := by
  have E := fsLarge_extreme_iff (K:=K) (v:=v) P ht hN (Or.inl hg)
  change P.piece N (fsLGroup (P.orderData K N) P.d v) _=_
  rw [hg] at E ⊢
  simp only [FSLargePlan.piece,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,show (3:ℕ)≠2 by decide,
    ite_false,ite_true,show (3:ℕ)≠4 by decide] at *
  by_cases H : P.extreme N 3 (fsLLocal (P.orderData K N) P.d K N v)
  · rw [ite_eq_left H,ite_eq_left (E.mp H)]
  · rw [ite_eq_right H,ite_eq_right (fun h=>H (E.mpr h))]

theorem fsLarge_piece_B (P : FSLargePlan) {K N v : ℕ} (ht : 2≤P.t) (hN : 3≤N)
    (hg : fsLGroup (P.orderData K N) P.d v=4) :
    fsLPiece (P.orderData K N) P.d K N v =
      if fsLLevel (P.orderData K N) P.d K N v=N-1 ∨
        (fsLLevel (P.orderData K N) P.d K N v=N-2 ∧ P.activeIndex (v%P.d)-P.t<P.t/2)
      then 0 else if P.reversed then 3 else 8 := by
  have E := fsLarge_extreme_iff (K:=K) (v:=v) P ht hN (Or.inr hg)
  change P.piece N (fsLGroup (P.orderData K N) P.d v) _=_
  rw [hg] at E ⊢
  simp only [FSLargePlan.piece,show (4:ℕ)≠0 by decide,show (4:ℕ)≠1 by decide,show (4:ℕ)≠2 by decide,
    show (4:ℕ)≠3 by decide,ite_false,ite_true] at *
  by_cases H : P.extreme N 4 (fsLLocal (P.orderData K N) P.d K N v)
  · rw [ite_eq_left H,ite_eq_left (E.mp H)]
  · rw [ite_eq_right H,ite_eq_right (fun h=>H (E.mpr h))]

theorem fsLarge_piece_M (P : FSLargePlan) {K N v g : ℕ} (ht : 2≤P.t)
    (hg : fsLGroup (P.orderData K N) P.d v=g) (h : g=5 ∨ g=6) :
    fsLPiece (P.orderData K N) P.d K N v =
      if g=5 then (if fsLLevel (P.orderData K N) P.d K N v<P.cut1 then 2 else 4)
      else (if fsLLevel (P.orderData K N) P.d K N v<P.cut2 then 7 else 9) := by
  let D := P.orderData K N
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have H : fsLLocal D P.d K N v/P.d=fsLLevel D P.d K N v := by
    unfold fsLLocal
    change (if P.reflection (fsLGroup D P.d v) then _ else _)/P.d=_
    rw [hg]
    have h' : g≠4 := by omega
    simp [FSLargePlan.reflection,h',fsLRaw_div hd]
  change P.piece N (fsLGroup D P.d v) (fsLLocal D P.d K N v)=_
  rw [hg]
  rcases h with rfl|rfl <;> simp [FSLargePlan.piece,H,D]

end LSZTightCycles.GeneralCycle
