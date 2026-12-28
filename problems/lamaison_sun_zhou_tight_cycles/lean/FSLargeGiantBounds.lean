module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeGiant
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset

theorem fsLarge_piece_six_count (P : FSLargePlan) {K N : ℕ} (hN : 0<N)
    (hKN : K<N) (hc : Nat.Coprime K N) (i : Fin (P.d*N)) :
    ((edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=6)).card=K*P.g2 := by
  have E : (edge (P.d*K) i).filter (fun x=>fsLPiece (P.orderData K N) P.d K N x.val=6)=
      fsResidueSet P.d K N i (Ico P.g1 (P.g1+P.g2)) := by
    ext x; simp [fsResidueSet,fsLarge_piece_six_iff]
  rw [E,fsResidueSet_card hN hKN hc i _ (by
    intro c hc
    have H := (mem_Ico.mp hc).2
    unfold FSLargePlan.d FSLargePlan.gsum
    omega),Nat.card_Ico]
  rw [Nat.add_sub_cancel_left]

-- Cardinality comparison for two disjoint pieces both within a filter.
theorem fs_piece_two_le {V : Type*} [DecidableEq V] (E : Finset V) (f : V→ℕ)
    (a b : ℕ) (hab : a≠b) (Q : ℕ→Prop) [DecidablePred Q]
    (ha : Q a) (hb : Q b) :
    (E.filter (fun x=>f x=a)).card+(E.filter (fun x=>f x=b)).card≤
      (E.filter (fun x=>Q (f x))).card := by
  have hd : Disjoint (E.filter (fun x=>f x=a)) (E.filter (fun x=>f x=b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [←card_union_of_disjoint hd]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];exact ha⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];exact hb⟩

theorem fs_piece_three_le {V : Type*} [DecidableEq V] (E : Finset V) (f : V→ℕ)
    (a b c : ℕ) (hab : a≠b) (hac : a≠c) (hbc : b≠c) (Q : ℕ→Prop) [DecidablePred Q]
    (ha : Q a) (hb : Q b) (hc : Q c) :
    (E.filter (fun x=>f x=a)).card+(E.filter (fun x=>f x=b)).card+
      (E.filter (fun x=>f x=c)).card≤(E.filter (fun x=>Q (f x))).card := by
  have hd : Disjoint (E.filter (fun x=>f x=a)) (E.filter (fun x=>f x=b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have he : Disjoint (E.filter (fun x=>f x=a)∪E.filter (fun x=>f x=b)) (E.filter (fun x=>f x=c)) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hx|hx
    · exact hac ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    · exact hbc ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [←card_union_of_disjoint hd,←card_union_of_disjoint he]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with hm|hx
  · rcases mem_union.mp hm with hx|hx
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];exact ha⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];exact hb⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];exact hc⟩

theorem fs_piece_complement {V : Type*} [DecidableEq V] (E : Finset V) (f : V→ℕ) (a : ℕ) :
    (E.filter (fun x=>f x<a)).card+(E.filter (fun x=>a≤f x)).card=E.card := by
  rw [←card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union,mem_filter]
    exact ⟨fun h=>h.elim And.left And.left,fun h=>if h' : f x<a then Or.inl ⟨h,h'⟩ else Or.inr ⟨h,by omega⟩⟩
  · apply disjoint_left.mpr
    intro x hx hy
    have H := (mem_filter.mp hx).2
    have J := (mem_filter.mp hy).2
    omega

theorem fs_piece_complement' {V : Type*} [DecidableEq V] (E : Finset V) (f : V→ℕ) (a : ℕ) :
    (E.filter (fun x=>f x≤a)).card+(E.filter (fun x=>a<f x)).card=E.card := by
  simpa only [Nat.lt_succ_iff,Nat.succ_le_iff] using fs_piece_complement E f (a+1)

theorem fsLarge_giant_bands (P : FSLargePlan) {K N g : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (i : Fin (P.d*N)) (hi : i.val<P.d)
    (hG : fsLGroup (P.orderData K N) P.d i.val=g) (hg : g<3) :
    let p:=rankPair (P.d*K) (P.ranks K N) i
    let low:=fun x=>K*P.g1+1≤x ∧ x+K*(P.g2+P.g3)≤P.d*K
    let high:=fun x=>K*(P.g1+P.g2)+1≤x ∧ x+K*P.g3≤P.d*K
    if g=0 then low p.1 ∧ p.2=3*P.t/2+1
    else if g=1 then high p.1 ∧ low p.2
    else p.1+3*P.t/2=P.d*K ∧ high p.2 := by
  let D := P.orderData K N
  let E := edge (P.d*K) i
  let E' := edge (P.d*K) (next i)
  let f := fun x : Fin (P.d*N)=>fsLPiece D P.d K N x.val
  let p:=rankPair (P.d*K) (P.ranks K N) i
  have hd : 0<P.d := by have H := fsLarge_d_ge P ht;omega
  have H := fsLarge_giant_wrap_extrema P ht hK hKN hc hk hn i hi hG hg
  have hiG : i.val<P.gsum := by
    change P.group (i.val%P.d)=g at hG
    rw [Nat.mod_eq_of_lt hi] at hG
    unfold FSLargePlan.gsum
    unfold FSLargePlan.group at hG
    split_ifs at hG <;> simp only [FSLargePlan.gsum] at * <;> omega
  have hnext : (next i).val=i.val+1 := by
    change (i.val+1)%(P.d*N)=_
    rw [Nat.mod_eq_of_lt (by nlinarith : i.val+1<P.d*N)]
  have hs : P.gsum<P.d := by
    unfold FSLargePlan.d
    have H := fsLarge_stride_pos P
    nlinarith
  have hnextd : (next i).val<P.d := by omega
  have hBE (j : Fin (P.d*N)) (hj : j.val≤P.gsum) (hjd : j.val<P.d) :
      ((edge (P.d*K) j).filter (fun x=>f x=0)).card=3*P.t/2 := by
    have L := fsLarge_extreme_row0_before P ht hK hKN hNK hc j hjd 4 (Or.inr rfl)
    have hbefore : j.val≤P.activeClass P.t := by
      unfold FSLargePlan.activeClass
      omega
    exact L (by simpa using hbefore)
  have hHE (j : Fin (P.d*N)) (hj : j.val≤P.gsum) (hjd : j.val<P.d) :
      ((edge (P.d*K) j).filter (fun x=>f x=11)).card=3*P.t/2 := by
    have L := fsLarge_extreme_row0_before P ht hK hKN hNK hc j hjd 3 (Or.inl rfl)
    have hbefore : j.val≤P.activeClass 0 := by
      unfold FSLargePlan.activeClass
      omega
    exact L (by simpa using hbefore)
  have E0 : (E.filter (fun x=>f x=0)).card=3*P.t/2 := hBE i (by omega) hi
  have E'0 : (E'.filter (fun x=>f x=0)).card=3*P.t/2 := hBE (next i) (by omega) hnextd
  have E11 : (E.filter (fun x=>f x=11)).card=3*P.t/2 := hHE i (by omega) hi
  have E'11 : (E'.filter (fun x=>f x=11)).card=3*P.t/2 := hHE (next i) (by omega) hnextd
  have E1 : (E.filter (fun x=>f x=1)).card=K*P.g1 := fsLarge_piece_one_count P (by omega) hKN hc i
  have E'1 : (E'.filter (fun x=>f x=1)).card=K*P.g1 := fsLarge_piece_one_count P (by omega) hKN hc (next i)
  have E6 : (E.filter (fun x=>f x=6)).card=K*P.g2 := fsLarge_piece_six_count P (by omega) hKN hc i
  have E'6 : (E'.filter (fun x=>f x=6)).card=K*P.g2 := fsLarge_piece_six_count P (by omega) hKN hc (next i)
  have E10 : (E.filter (fun x=>f x=10)).card=K*P.g3 := fsLarge_piece_ten_count P (by omega) hKN hc i
  have E'10 : (E'.filter (fun x=>f x=10)).card=K*P.g3 := fsLarge_piece_ten_count P (by omega) hKN hc (next i)
  have Ecard : E.card=P.d*K := edge_card (by omega) i
  have E'card : E'.card=P.d*K := edge_card (by omega) (next i)
  have fbound (x : Fin (P.d*N)) : f x≤11 := by
    change P.piece N _ _≤11
    unfold FSLargePlan.piece
    split_ifs <;> omega
  dsimp only at H ⊢
  interval_cases g
  · simp only [ite_true,show (0:ℕ)≠1 by decide,ite_false] at H ⊢
    change p.1+(E.filter (fun x=>1<f x)).card=P.d*K ∧
      p.2=(E'.filter (fun x=>f x<1)).card+1 at H
    have A0 : (E'.filter (fun x=>f x<1))=E'.filter (fun x=>f x=0) := by
      ext x; simp
    rw [A0,E'0] at H
    have Hlo := fs_piece_two_le E f 0 1 (by decide) (fun q=>q≤1) (by decide) (by decide)
    rw [E0,E1] at Hlo
    have Hhi := fs_piece_two_le E f 6 10 (by decide) (fun q=>1<q) (by decide) (by decide)
    rw [E6,E10] at Hhi
    have HE := fs_piece_complement' E f 1
    rw [Ecard] at HE
    change (K*P.g1+1≤p.1 ∧ p.1+K*(P.g2+P.g3)≤P.d*K) ∧ p.2=3*P.t/2+1
    rw [Nat.mul_add]
    omega
  · simp only [show (1:ℕ)≠0 by decide,ite_false,ite_true] at H ⊢
    change p.1+(E.filter (fun x=>6<f x)).card=P.d*K ∧
      p.2=(E'.filter (fun x=>f x<6)).card+1 at H
    have Hlo := fs_piece_three_le E f 0 1 6 (by decide) (by decide) (by decide) (fun q=>q≤6) (by decide) (by decide) (by decide)
    rw [E0,E1,E6] at Hlo
    have Hhi : K*P.g3≤(E.filter (fun x=>6<f x)).card := by
      rw [←E10]
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];decide⟩
    have H'lo : K*P.g1≤(E'.filter (fun x=>f x<6)).card := by
      rw [←E'1]
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by rw [(mem_filter.mp hx).2];decide⟩
    have H'hi := fs_piece_three_le E' f 6 10 11 (by decide) (by decide) (by decide) (fun q=>6≤q) (by decide) (by decide) (by decide)
    rw [E'6,E'10,E'11] at H'hi
    have HE := fs_piece_complement' E f 6
    have HE' := fs_piece_complement E' f 6
    rw [Ecard] at HE
    rw [E'card] at HE'
    change (K*(P.g1+P.g2)+1≤p.1 ∧ p.1+K*P.g3≤P.d*K) ∧ (K*P.g1+1≤p.2 ∧ p.2+K*(P.g2+P.g3)≤P.d*K)
    simp only [Nat.mul_add]
    omega
  · simp only [show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false] at H ⊢
    change p.1+(E.filter (fun x=>10<f x)).card=P.d*K ∧
      p.2=(E'.filter (fun x=>f x<10)).card+1 at H
    have A11 : (E.filter (fun x=>10<f x))=E.filter (fun x=>f x=11) := by
      ext x
      simp only [mem_filter]
      have hx := fbound x
      constructor <;> rintro ⟨hE,h⟩ <;> exact ⟨hE,by omega⟩
    rw [A11,E11] at H
    have H'lo := fs_piece_two_le E' f 1 6 (by decide) (fun q=>q<10) (by decide) (by decide)
    rw [E'1,E'6] at H'lo
    have H'hi := fs_piece_two_le E' f 10 11 (by decide) (fun q=>10≤q) (by decide) (by decide)
    rw [E'10,E'11] at H'hi
    have HE' := fs_piece_complement E' f 10
    rw [E'card] at HE'
    change p.1+3*P.t/2=P.d*K ∧ (K*(P.g1+P.g2)+1≤p.2 ∧ p.2+K*P.g3≤P.d*K)
    simp only [Nat.mul_add]
    omega

end LSZTightCycles.GeneralCycle
