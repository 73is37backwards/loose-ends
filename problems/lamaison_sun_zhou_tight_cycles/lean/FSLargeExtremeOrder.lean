module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeExtremeBase
@[expose] public section

namespace LSZTightCycles.GeneralCycle
open Finset

def fsHExtreme (P : FSLargePlan) (K N v : ℕ) : Prop :=
  fsLLevel (P.orderData K N) P.d K N v=N-1 ∨
    (fsLLevel (P.orderData K N) P.d K N v=N-2 ∧ P.activeIndex (v%P.d)<P.t/2)

def fsBExtreme (P : FSLargePlan) (K N v : ℕ) : Prop :=
  fsLLevel (P.orderData K N) P.d K N v=N-1 ∨
    (fsLLevel (P.orderData K N) P.d K N v=N-2 ∧ P.activeIndex (v%P.d)-P.t<P.t/2)

theorem fsLarge_piece_le11 (P : FSLargePlan) (K N v : ℕ) :
    fsLPiece (P.orderData K N) P.d K N v ≤ 11 := by
  change P.piece N _ _ ≤ 11
  unfold FSLargePlan.piece
  split_ifs <;> omega

theorem fsLarge_piece11_iff (P : FSLargePlan) (K N v : ℕ) (ht : 2≤P.t) (hN : 3≤N) :
    fsLPiece (P.orderData K N) P.d K N v=11 ↔
      fsLGroup (P.orderData K N) P.d v=3 ∧ fsHExtreme P K N v := by
  by_cases hg : fsLGroup (P.orderData K N) P.d v=3
  · rw [fsLarge_piece_H P ht hN hg]
    unfold fsHExtreme
    split_ifs <;> simp_all
  · change P.piece N (fsLGroup (P.orderData K N) P.d v) _=11 ↔ _
    unfold FSLargePlan.piece
    split_ifs <;> simp_all

theorem fsLarge_piece0_iff (P : FSLargePlan) (K N v : ℕ) (ht : 2≤P.t) (hN : 3≤N) :
    fsLPiece (P.orderData K N) P.d K N v=0 ↔
      fsLGroup (P.orderData K N) P.d v=4 ∧ fsBExtreme P K N v := by
  by_cases hg : fsLGroup (P.orderData K N) P.d v=4
  · rw [fsLarge_piece_B P ht hN hg]
    unfold fsBExtreme
    split_ifs <;> simp_all
  · change P.piece N (fsLGroup (P.orderData K N) P.d v) _=0 ↔ _
    unfold FSLargePlan.piece
    split_ifs <;> simp_all

theorem fsLarge_activeIndex_mono (P : FSLargePlan) : Monotone P.activeIndex := by
  intro a b hab
  unfold FSLargePlan.activeIndex
  exact Nat.div_le_div_right (Nat.sub_le_sub_right hab _)

theorem fsLarge_H_extreme_up (P : FSLargePlan) {K N v x : ℕ} (ht : 2≤P.t) (hN : 3≤N)
    (hv : fsHExtreme P K N v)
    (hraw : fsLRaw (P.orderData K N) P.d K N v < fsLRaw (P.orderData K N) P.d K N x) :
    fsHExtreme P K N x := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht; omega
  have hb : fsLLevel (P.orderData K N) P.d K N x<N := fsLevel_bound (by omega)
  rcases (fsLRaw_lt_iff hd).mp hraw with h|⟨he,hc⟩
  · unfold fsHExtreme at *
    omega
  · unfold fsHExtreme at *
    have hm := fsLarge_activeIndex_mono P (Nat.le_of_lt hc)
    omega

theorem fsLarge_B_extreme_up (P : FSLargePlan) {K N v x : ℕ} (ht : 2≤P.t) (hN : 3≤N)
    (hv : fsBExtreme P K N v)
    (hraw : fsLRaw (P.orderData K N) P.d K N v < fsLRaw (P.orderData K N) P.d K N x) :
    fsBExtreme P K N x := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht; omega
  have hb : fsLLevel (P.orderData K N) P.d K N x<N := fsLevel_bound (by omega)
  rcases (fsLRaw_lt_iff hd).mp hraw with h|⟨he,hc⟩
  · unfold fsBExtreme at *
    omega
  · unfold fsBExtreme at *
    have hm := fsLarge_activeIndex_mono P (Nat.le_of_lt hc)
    omega

theorem fsLarge_key_H_extreme (P : FSLargePlan) {K N v x : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hg : fsLGroup (P.orderData K N) P.d v=3)
    (hv : fsHExtreme P K N v) :
    fsLKey (P.orderData K N) P.d K N v < fsLKey (P.orderData K N) P.d K N x ↔
    fsLGroup (P.orderData K N) P.d x=3 ∧
      fsLRaw (P.orderData K N) P.d K N v < fsLRaw (P.orderData K N) P.d K N x := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht; omega
  have hgb : ∀ c<P.d,(P.orderData K N).group c<P.d*N := fun c hc => fsLarge_group_bound P ht hN hc
  have hp := (fsLarge_piece11_iff P K N v ht hN).mpr ⟨hg,hv⟩
  rw [fsLKey_lt_iff hd (by omega) hgb,hp]
  have hx := fsLarge_piece_le11 P K N x
  constructor
  · rintro (h|⟨he,h⟩)
    · omega
    · obtain ⟨hgx,_⟩ := (fsLarge_piece11_iff P K N x ht hN).mp he.symm
      refine ⟨hgx,?_⟩
      rw [hg,hgx] at h
      simp only [lt_irrefl,false_or,true_and] at h
      change fsLLocal (P.orderData K N) P.d K N v < fsLLocal (P.orderData K N) P.d K N x at h
      unfold fsLLocal at h
      rw [hg,hgx] at h
      exact h
  · rintro ⟨hgx,h⟩
    have hex := fsLarge_H_extreme_up P ht hN hv h
    have hpx := (fsLarge_piece11_iff P K N x ht hN).mpr ⟨hgx,hex⟩
    right
    refine ⟨hpx.symm,Or.inr ⟨hg.trans hgx.symm,?_⟩⟩
    unfold fsLLocal
    rw [hg,hgx]
    exact h

theorem fsLarge_key_B_extreme (P : FSLargePlan) {K N v x : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hg : fsLGroup (P.orderData K N) P.d v=4)
    (hv : fsBExtreme P K N v) :
    fsLKey (P.orderData K N) P.d K N x < fsLKey (P.orderData K N) P.d K N v ↔
    fsLGroup (P.orderData K N) P.d x=4 ∧
      fsLRaw (P.orderData K N) P.d K N v < fsLRaw (P.orderData K N) P.d K N x := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht; omega
  have hgb : ∀ c<P.d,(P.orderData K N).group c<P.d*N := fun c hc => fsLarge_group_bound P ht hN hc
  have hp := (fsLarge_piece0_iff P K N v ht hN).mpr ⟨hg,hv⟩
  have hrv : fsLRaw (P.orderData K N) P.d K N v<P.d*N := fsLRaw_lt hd (by omega)
  have hrx : fsLRaw (P.orderData K N) P.d K N x<P.d*N := fsLRaw_lt hd (by omega)
  rw [fsLKey_lt_iff hd (by omega) hgb,hp]
  constructor
  · rintro (h|⟨he,h⟩)
    · omega
    · obtain ⟨hgx,_⟩ := (fsLarge_piece0_iff P K N x ht hN).mp he
      refine ⟨hgx,?_⟩
      rw [hg,hgx] at h
      simp only [lt_irrefl,false_or,true_and] at h
      change fsLLocal (P.orderData K N) P.d K N x < fsLLocal (P.orderData K N) P.d K N v at h
      unfold fsLLocal at h
      rw [hg,hgx] at h
      change P.d*N-1-fsLRaw (P.orderData K N) P.d K N x < P.d*N-1-fsLRaw (P.orderData K N) P.d K N v at h
      omega
  · rintro ⟨hgx,h⟩
    have hex := fsLarge_B_extreme_up P ht hN hv h
    have hpx := (fsLarge_piece0_iff P K N x ht hN).mpr ⟨hgx,hex⟩
    right
    refine ⟨hpx,Or.inr ⟨hgx.trans hg.symm,?_⟩⟩
    unfold fsLLocal
    rw [hg,hgx]
    change P.d*N-1-fsLRaw (P.orderData K N) P.d K N x < P.d*N-1-fsLRaw (P.orderData K N) P.d K N v
    omega

theorem fsLarge_rank_B_extreme (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (E : Finset (Fin (P.d*N))) (v : Fin (P.d*N))
    (hg : fsLGroup (P.orderData K N) P.d v.val=4) (hv : fsBExtreme P K N v.val) :
    rankCount (P.ranks K N) E v =
      (E.filter (fun x => fsLGroup (P.orderData K N) P.d x.val=4 ∧
        fsLRaw (P.orderData K N) P.d K N v.val < fsLRaw (P.orderData K N) P.d K N x.val)).card := by
  change rankCount (fsKeyRank (P.d*N) (fsLKey (P.orderData K N) P.d K N)) E v=_
  rw [fsKeyRank_count]
  congr 1
  ext x
  simp only [mem_filter]
  exact and_congr_right (fun _=>fsLarge_key_B_extreme P ht hN hg hv)

theorem fsLarge_rank_H_extreme (P : FSLargePlan) {K N : ℕ}
    (ht : 2≤P.t) (hN : 3≤N) (hc : Nat.Coprime K N) (hn : P.d*K+2≤P.d*N)
    (i v : Fin (P.d*N)) (hmem : v∈edge (P.d*K) i)
    (hg : fsLGroup (P.orderData K N) P.d v.val=3) (hv : fsHExtreme P K N v.val) :
    rankCount (P.ranks K N) (edge (P.d*K) i) v+1+
      ((edge (P.d*K) i).filter (fun x => fsLGroup (P.orderData K N) P.d x.val=3 ∧
        fsLRaw (P.orderData K N) P.d K N v.val < fsLRaw (P.orderData K N) P.d K N x.val)).card=P.d*K := by
  have hP := fsLarge_rank_order P ht hN hc
  have H := rankCount_reverse hn hP i v hmem
  have he : rankCount (reverseRank (P.d*N) (P.ranks K N)) (edge (P.d*K) i) v =
      ((edge (P.d*K) i).filter (fun x => fsLGroup (P.orderData K N) P.d x.val=3 ∧
        fsLRaw (P.orderData K N) P.d K N v.val < fsLRaw (P.orderData K N) P.d K N x.val)).card := by
    unfold rankCount
    congr 1
    ext x
    simp only [mem_filter]
    refine and_congr_right (fun _=>?_ )
    have hb1 := (hP.1 v).2
    have hb2 := (hP.1 x).2
    have hr : reverseRank (P.d*N) (P.ranks K N) x.val <
        reverseRank (P.d*N) (P.ranks K N) v.val ↔ P.ranks K N v.val < P.ranks K N x.val := by
      unfold reverseRank
      omega
    rw [hr]
    change fsKeyRank (P.d*N) (fsLKey (P.orderData K N) P.d K N) v.val <
      fsKeyRank (P.d*N) (fsLKey (P.orderData K N) P.d K N) x.val ↔ _
    rw [fsKeyRank_lt_iff v x]
    exact fsLarge_key_H_extreme P ht hN hg hv
  rw [he] at H
  omega

end LSZTightCycles.GeneralCycle
