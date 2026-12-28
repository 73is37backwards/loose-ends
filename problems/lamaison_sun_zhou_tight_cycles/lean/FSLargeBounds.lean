module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeDiagonal
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

noncomputable def fsLowerPiece (D : FSLargeOrderData) (d K N : ℕ) (E : Finset (Fin (d*N))) (p : ℕ) :=
  E.filter (fun x=>fsLPiece D d K N x.val<p)

noncomputable def fsUpperPiece (D : FSLargeOrderData) (d K N : ℕ) (E : Finset (Fin (d*N))) (p : ℕ) :=
  E.filter (fun x=>p<fsLPiece D d K N x.val)

/-- The palette rank lies in the interval occupied by the absolute piece. -/
theorem fsLarge_rank_piece_bounds {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N)
    (hc : Nat.Coprime K N) (hg : ∀ c<d,D.group c<d*N) (hn : d*K+2≤d*N)
    (i v : Fin (d*N)) (hv : v∈edge (d*K) i) :
    (fsLowerPiece D d K N (edge (d*K) i) (fsLPiece D d K N v.val)).card+1 ≤
      rankCount (fsLRank D d K N) (edge (d*K) i) v+1 ∧
    rankCount (fsLRank D d K N) (edge (d*K) i) v+1+
      (fsUpperPiece D d K N (edge (d*K) i) (fsLPiece D d K N v.val)).card ≤ d*K := by
  let E := edge (d*K) i
  let P := fsLRank D d K N
  have hP := fsLRank_order hd hN hc hg
  have H1 : fsLowerPiece D d K N E (fsLPiece D d K N v.val) ⊆ E.filter (fun x=>P x.val<P v.val) := by
    intro x hx
    obtain ⟨hxe,hxp⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxe,?_⟩
    change fsKeyRank (d*N) (fsLKey D d K N) x.val < fsKeyRank (d*N) (fsLKey D d K N) v.val
    rw [fsKeyRank_lt_iff,fsLKey_lt_iff hd hN hg]
    exact Or.inl hxp
  have H2 : fsUpperPiece D d K N E (fsLPiece D d K N v.val) ⊆
      E.filter (fun x=>reverseRank (d*N) P x.val<reverseRank (d*N) P v.val) := by
    intro x hx
    obtain ⟨hxe,hxp⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxe,?_⟩
    have hp : P v.val<P x.val := by
      change fsKeyRank (d*N) (fsLKey D d K N) v.val < fsKeyRank (d*N) (fsLKey D d K N) x.val
      rw [fsKeyRank_lt_iff,fsLKey_lt_iff hd hN hg]
      exact Or.inl hxp
    have Hx := (hP.1 x).2
    have Hv := (hP.1 v).2
    change P x.val≤d*N at Hx
    change P v.val≤d*N at Hv
    unfold reverseRank
    omega
  have c1 : (fsLowerPiece D d K N E (fsLPiece D d K N v.val)).card≤rankCount P E v := card_le_card H1
  have c2 : (fsUpperPiece D d K N E (fsLPiece D d K N v.val)).card≤rankCount (reverseRank (d*N) P) E v := card_le_card H2
  have H := rankCount_reverse hn hP i v hv
  change rankCount (reverseRank (d*N) P) E v+rankCount P E v+1=d*K at H
  change (fsLowerPiece D d K N E (fsLPiece D d K N v.val)).card+1 ≤ rankCount P E v+1 ∧ rankCount P E v+1+(fsUpperPiece D d K N E (fsLPiece D d K N v.val)).card≤d*K
  omega

/-- At a lift's wrap the outgoing raw order is maximal among vertices of its
group in the old window. -/
theorem fsLarge_wrap_raw_max {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hKN : K<N)
    (hc : Nat.Coprime K N) (i x : Fin (d*N)) (hx : x∈edge (d*K) i)
    (hg : fsLGroup D d x.val=fsLGroup D d i.val) (hw : fsLLevel D d K N i.val=N-1) :
    fsLRaw D d K N x.val≤fsLRaw D d K N i.val := by
  have hN : 0<N := by omega
  have H := fsLevel_bound (K:=K) (N:=N) (phase:=D.phase (fsLGroup D d x.val)) (q:=x.val/d) hN
  by_contra! h
  rw [fsLRaw_lt_iff hd] at h
  have hlev : fsLLevel D d K N x.val<N := H
  rw [hw] at h
  have E : fsLLevel D d K N x.val=fsLLevel D d K N i.val := by omega
  have hr : x.val%d < i.val%d := by omega
  have hqX : x.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have hqI : i.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  unfold fsLLevel at E
  rw [hg] at E
  exact fs_same_row_before_absent hd hKN i x (fsLevel_inj hN hc hqX hqI E) hr hx

/-- At a lift's wrap the incoming raw order is minimal in the new window
within the same group. -/
theorem fsLarge_wrap_raw_min {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hKN : K<N)
    (hc : Nat.Coprime K N) (hk : 3≤d*K) (hn : d*K+2≤d*N)
    (i x : Fin (d*N)) (hx : x∈edge (d*K) (next i))
    (hg : fsLGroup D d x.val=fsLGroup D d i.val) (hw : fsLLevel D d K N i.val=N-1) :
    fsLRaw D d K N (incoming (d*K) i).val≤fsLRaw D d K N x.val := by
  let j := incoming (d*K) i
  have hN : 0<N := by omega
  have hN' : 1<N := by
    by_contra! H
    have hK0 : K=0 := by omega
    simp [hK0] at hk
  have g : fsLGroup D d j.val=fsLGroup D d i.val := by
    change fsLGroup D d ((i.val+d*K)%(d*N))=_
    exact fsLGroup_step hd hN
  have lev : fsLLevel D d K N j.val=0 := by
    change fsLLevel D d K N ((i.val+d*K)%(d*N))=0
    rw [fsLLevel_step hd hN' hc,hw,show N-1+1=N by omega,Nat.mod_self]
  by_contra! h
  change fsLRaw D d K N x.val<fsLRaw D d K N j.val at h
  have hxj : x≠j := fun e=> (lt_irrefl _) (by simpa only [e] using h)
  have H := fsLRaw_lt_iff (D:=D) (K:=K) (N:=N) (a:=x.val) (b:=j.val) hd
  rw [H,lev] at h
  have eqlev : fsLLevel D d K N x.val=fsLLevel D d K N j.val := by omega
  have hres : j.val%d < x.val%d := by omega
  have hqX : x.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have hqJ : j.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  unfold fsLLevel at eqlev
  rw [hg,g] at eqlev
  have he := fsLevel_inj hN hc hqX hqJ eqlev
  rw [fs_incoming_div hd hN] at he
  have hx' : x∈shadow (d*K) (next i) j := mem_erase.mpr ⟨hxj,hx⟩
  rw [←consecutive_shadow_eq hk hn i] at hx'
  have hxold := (mem_erase.mp hx').2
  rw [fs_incoming_mod hd hN] at hres
  exact fs_incoming_row_after_absent hd hKN i x he (Nat.le_of_lt hres) hxold

end LSZTightCycles.GeneralCycle
