module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeBounds
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePlanRanks
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

theorem fsLarge_rank_min_piece {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N)
    (hg : ∀ c<d,D.group c<d*N) (E : Finset (Fin (d*N))) (v : Fin (d*N))
    (hmin : ∀ x∈E, fsLPiece D d K N x.val=fsLPiece D d K N v.val →
      ¬fsLKey D d K N x.val<fsLKey D d K N v.val) :
    rankCount (fsLRank D d K N) E v = (fsLowerPiece D d K N E (fsLPiece D d K N v.val)).card := by
  apply fsRankCount_eq_of_filter
  intro x
  change (x∈E.filter (fun y=>fsLPiece D d K N y.val<fsLPiece D d K N v.val)) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hx,hp⟩
    exact ⟨hx,(fsLKey_lt_iff hd hN hg).mpr (Or.inl hp)⟩
  · rintro ⟨hx,hq⟩
    rcases (fsLKey_lt_iff hd hN hg).mp hq with H|⟨H,_⟩
    · exact ⟨hx,H⟩
    · exact False.elim (hmin x hx H hq)

set_option maxHeartbeats 1500000 in
theorem fsLarge_rank_max_piece {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N)
    (hc : Nat.Coprime K N) (hg : ∀ c<d,D.group c<d*N) (hn : d*K+2≤d*N)
    (i v : Fin (d*N)) (hv : v∈edge (d*K) i)
    (hmax : ∀ x∈edge (d*K) i, fsLPiece D d K N x.val=fsLPiece D d K N v.val →
      ¬fsLKey D d K N v.val<fsLKey D d K N x.val) :
    rankCount (fsLRank D d K N) (edge (d*K) i) v+1+
      (fsUpperPiece D d K N (edge (d*K) i) (fsLPiece D d K N v.val)).card=d*K := by
  let P := fsLRank D d K N
  have hP := fsLRank_order hd hN hc hg
  let E := edge (d*K) i
  have H := rankCount_reverse hn hP i v hv
  have eq : rankCount (reverseRank (d*N) P) E v = (fsUpperPiece D d K N E (fsLPiece D d K N v.val)).card := by
    change (E.filter (fun x=>reverseRank (d*N) P x.val<reverseRank (d*N) P v.val)).card= (fsUpperPiece D d K N E (fsLPiece D d K N v.val)).card
    congr 1
    ext x
    unfold fsUpperPiece
    simp only [mem_filter]
    have hpX : P x.val≤d*N := (hP.1 x).2
    have hpV : P v.val≤d*N := (hP.1 v).2
    constructor
    · rintro ⟨hx,hq⟩
      have hp : P v.val<P x.val := by unfold reverseRank at hq;omega
      have H' := (fsKeyRank_lt_iff v x).mp hp
      rcases (fsLKey_lt_iff hd hN hg).mp H' with J|⟨J,_⟩
      · exact ⟨hx,J⟩
      · exact False.elim (hmax x hx J.symm H')
    · rintro ⟨hx,hp⟩
      have H' : P v.val<P x.val := (fsKeyRank_lt_iff v x).mpr ((fsLKey_lt_iff hd hN hg).mpr (Or.inl hp))
      exact ⟨hx,by unfold reverseRank;omega⟩
  change rankCount (reverseRank (d*N) P) E v+rankCount P E v+1=d*K at H
  rw [eq] at H
  change rankCount P E v+1+(fsUpperPiece D d K N E (fsLPiece D d K N v.val)).card=d*K
  omega

/-- At each wrap in a piece uniquely belonging to one group, exact endpoint
ranks are the extreme positions of their respective pieces. -/
theorem fsLarge_wrap_piece_extrema {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hKN : K<N)
    (hc : Nat.Coprime K N) (hk : 3≤d*K) (hn : d*K+2≤d*N) (hg : ∀ c<d,D.group c<d*N)
    (i : Fin (d*N)) (hw : fsLLevel D d K N i.val=N-1)
    (hout : ∀ x : Fin (d*N), fsLPiece D d K N x.val=fsLPiece D d K N i.val →
      fsLGroup D d x.val=fsLGroup D d i.val)
    (hin : ∀ x : Fin (d*N), fsLPiece D d K N x.val=fsLPiece D d K N (incoming (d*K) i).val →
      fsLGroup D d x.val=fsLGroup D d i.val) :
    let p:=rankPair (d*K) (fsLRank D d K N) i
    let lo:= (fsLowerPiece D d K N (edge (d*K) i) (fsLPiece D d K N i.val)).card
    let hi:= (fsUpperPiece D d K N (edge (d*K) i) (fsLPiece D d K N i.val)).card
    let lo':= (fsLowerPiece D d K N (edge (d*K) (next i)) (fsLPiece D d K N (incoming (d*K) i).val)).card
    let hi':= (fsUpperPiece D d K N (edge (d*K) (next i)) (fsLPiece D d K N (incoming (d*K) i).val)).card
    if D.reflect (fsLGroup D d i.val) then p.1=lo+1 ∧ p.2+hi'=d*K
    else p.1+hi=d*K ∧ p.2=lo'+1 := by
  let j := incoming (d*K) i
  let P := fsLRank D d K N
  have hN : 0<N := by omega
  have g : fsLGroup D d j.val=fsLGroup D d i.val := by
    change fsLGroup D d ((i.val+d*K)%(d*N))=_
    exact fsLGroup_step hd hN
  have hbound (v : Fin (d*N)) := fsLRaw_lt (D:=D) (K:=K) (v:=v.val) hd hN
  have maxraw (x : Fin (d*N)) (hx : x∈edge (d*K) i) (hp : fsLPiece D d K N x.val=fsLPiece D d K N i.val) :=
    fsLarge_wrap_raw_max hd hKN hc i x hx (hout x hp) hw
  have minraw (x : Fin (d*N)) (hx : x∈edge (d*K) (next i)) (hp : fsLPiece D d K N x.val=fsLPiece D d K N j.val) :=
    fsLarge_wrap_raw_min hd hKN hc hk hn i x hx (hin x hp) hw
  dsimp only
  by_cases hr : D.reflect (fsLGroup D d i.val)=true
  · simp only [hr,ite_true]
    constructor
    · change rankCount P (edge (d*K) i) i+1=_+1
      rw [fsLarge_rank_min_piece hd hN hg]
      intro x hx hp hlt
      have ge := hout x hp
      have H := maxraw x hx hp
      rw [fsLKey_lt_iff hd hN hg,hp,ge] at hlt
      simp only [lt_irrefl,false_or,true_and] at hlt
      unfold fsLLocal at hlt
      rw [ge,hr] at hlt
      simp only [ite_true] at hlt
      have hxB := hbound x
      have hiB := hbound i
      omega
    · change rankCount P (edge (d*K) (next i)) j+1+_=d*K
      apply fsLarge_rank_max_piece hd hN hc hg hn (next i) j (incoming_mem hk hn i)
      intro x hx hp hlt
      have ge := (hin x hp).trans g.symm
      have H := minraw x hx hp
      change fsLRaw D d K N j.val≤fsLRaw D d K N x.val at H
      rw [fsLKey_lt_iff hd hN hg,hp,ge] at hlt
      simp only [lt_irrefl,false_or,true_and] at hlt
      unfold fsLLocal at hlt
      rw [ge,g,hr] at hlt
      simp only [ite_true] at hlt
      have hxB := hbound x
      have hjB := hbound j
      omega
  · have hf : D.reflect (fsLGroup D d i.val)=false := Bool.eq_false_iff.mpr hr
    simp only [hf,Bool.false_eq_true,ite_false]
    constructor
    · change rankCount P (edge (d*K) i) i+1+_=d*K
      apply fsLarge_rank_max_piece hd hN hc hg hn i i (current_mem hk hn i)
      intro x hx hp hlt
      have ge := hout x hp
      have H := maxraw x hx hp
      rw [fsLKey_lt_iff hd hN hg,hp,ge] at hlt
      simp only [lt_irrefl,false_or,true_and] at hlt
      unfold fsLLocal at hlt
      rw [ge,hf] at hlt
      simp only [Bool.false_eq_true,ite_false] at hlt
      omega
    · change rankCount P (edge (d*K) (next i)) j+1=_+1
      rw [fsLarge_rank_min_piece hd hN hg]
      intro x hx hp hlt
      have ge := (hin x hp).trans g.symm
      have H := minraw x hx hp
      change fsLRaw D d K N j.val≤fsLRaw D d K N x.val at H
      rw [fsLKey_lt_iff hd hN hg,hp,ge] at hlt
      simp only [lt_irrefl,false_or,true_and] at hlt
      unfold fsLLocal at hlt
      rw [ge,g,hf] at hlt
      simp only [Bool.false_eq_true,ite_false] at hlt
      omega

end LSZTightCycles.GeneralCycle
