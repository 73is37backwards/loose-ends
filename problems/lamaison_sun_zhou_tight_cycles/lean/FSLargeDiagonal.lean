module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeOrder
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSRankList
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fs_incoming_val {d K N : ℕ} (hd : 0<d) (hN : 0<N) (i : Fin (d*N)) :
    (incoming (d*K) i).val = d*((i.val/d+K)%N)+i.val%d := by
  have h : i.val%d<d := Nat.mod_lt _ hd
  have H : i.val+d*K=d*(i.val/d+K)+i.val%d := by
    rw [Nat.mul_add]
    have he := Nat.div_add_mod i.val d
    omega
  change (i.val+d*K)%(d*N)=_
  rw [H,fs_mul_mod_add hN h]

theorem fs_incoming_mod {d K N : ℕ} (hd : 0<d) (hN : 0<N) (i : Fin (d*N)) :
    (incoming (d*K) i).val%d = i.val%d := by
  rw [fs_incoming_val hd hN,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.mod_lt _ hd)]

theorem fs_incoming_div {d K N : ℕ} (hd : 0<d) (hN : 0<N) (i : Fin (d*N)) :
    (incoming (d*K) i).val/d = (i.val/d+K)%N := by
  rw [fs_incoming_val hd hN,Nat.mul_add_div hd,Nat.div_eq_of_lt (Nat.mod_lt _ hd),Nat.add_zero]

theorem fs_same_row_before_absent {d K N : ℕ} (hd : 0<d) (hKN : K<N)
    (i x : Fin (d*N)) (hq : x.val/d=i.val/d) (hc : x.val%d < i.val%d) :
    x∉edge (d*K) i := by
  have hN : 0<N := by omega
  have hk : d*K≤d*N := Nat.mul_le_mul_left d (by omega)
  rw [←fs_window_edge hk]
  have HQ : i.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have H := fs_window_row (d:=d) (N:=N) (K:=K) (b:=i.val%d) (c:=x.val%d)
    (q:=i.val/d) (s:=x.val/d) hN (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) HQ (by rw [hq]; exact HQ)
  rw [Nat.div_add_mod,Nat.div_add_mod] at H
  rw [H,fsStart,ite_eq_left hc,hq]
  have E : i.val/d+N-(i.val/d+1)=N-1 := by omega
  rw [E,Nat.mod_eq_of_lt (by omega : N-1<N)]
  omega

theorem fs_incoming_row_after_absent {d K N : ℕ} (hd : 0<d) (hKN : K<N)
    (i x : Fin (d*N)) (hq : x.val/d=(i.val/d+K)%N) (hc : i.val%d ≤ x.val%d) :
    x∉edge (d*K) i := by
  have hN : 0<N := by omega
  have hk : d*K≤d*N := Nat.mul_le_mul_left d (by omega)
  rw [←fs_window_edge hk]
  have HQ : i.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have H := fs_window_row (d:=d) (N:=N) (K:=K) (b:=i.val%d) (c:=x.val%d)
    (q:=i.val/d) (s:=x.val/d) hN (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) HQ (by rw [hq]; exact Nat.mod_lt _ hN)
  rw [Nat.div_add_mod,Nat.div_add_mod] at H
  rw [H,fsStart,ite_eq_right (by omega : ¬ x.val%d < i.val%d),Nat.add_zero,hq]
  have E : (((i.val/d+K)%N)+N-i.val/d)%N=K := by
    by_cases h : i.val/d+K<N
    · rw [Nat.mod_eq_of_lt h,show i.val/d+K+N-i.val/d=N+K by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt hKN]
    · rw [Nat.mod_eq_sub_mod (by omega : N ≤ i.val/d+K),Nat.mod_eq_of_lt (by omega : i.val/d+K-N < N),
        show i.val/d+K-N+N-i.val/d=K by omega,Nat.mod_eq_of_lt hKN]
  rw [E]
  exact lt_irrefl _

theorem fsLRaw_eq_of_same_group {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N)
    (hc : Nat.Coprime K N) {a b : Fin (d*N)}
    (hg : fsLGroup D d a.val=fsLGroup D d b.val)
    (h : fsLRaw D d K N a.val=fsLRaw D d K N b.val) : a=b := by
  have hm := congrArg (· % d) h
  rw [fsLRaw_mod hd,fsLRaw_mod hd] at hm
  have ec : a.val%d=b.val%d := by have H := Nat.mod_lt a.val hd; have J := Nat.mod_lt b.val hd; omega
  have H := congrArg (· /d) h
  rw [fsLRaw_div hd,fsLRaw_div hd] at H
  unfold fsLLevel at H
  rw [hg] at H
  have aq : a.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have bq : b.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have eq := fsLevel_inj hN hc aq bq H
  apply Fin.ext
  have e1 := Nat.div_add_mod a.val d
  have e2 := Nat.div_add_mod b.val d
  rw [eq,ec] at e1
  exact e1.symm.trans e2

/-- A nonwrap transition has no group member of the common shadow between
its two original quotient-level keys. -/
theorem fsLRaw_cut {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (_hK : 0<K) (hKN : K<N)
    (hc : Nat.Coprime K N) (i x : Fin (d*N))
    (hx : x∈shadow (d*K) i i) (hg : fsLGroup D d x.val=fsLGroup D d i.val)
    (hnw : fsLLevel D d K N i.val+1<N) :
    fsLRaw D d K N x.val < fsLRaw D d K N i.val ↔
      fsLRaw D d K N x.val < fsLRaw D d K N (incoming (d*K) i).val := by
  let j := incoming (d*K) i
  have hN : 0<N := by omega
  have eGroup : fsLGroup D d j.val=fsLGroup D d i.val := by
    change fsLGroup D d ((i.val+d*K)%(d*N))=_
    exact fsLGroup_step hd hN
  have eLevel : fsLLevel D d K N j.val=fsLLevel D d K N i.val+1 := by
    change fsLLevel D d K N ((i.val+d*K)%(d*N))=_
    rw [fsLLevel_step hd (by omega) hc,Nat.mod_eq_of_lt hnw]
  have emod : j.val%d=i.val%d := fs_incoming_mod hd hN i
  have eqi : x≠i := (mem_erase.mp hx).1
  have hxe : x∈edge (d*K) i := (mem_erase.mp hx).2
  have hqX : x.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have hqI : i.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have hqJ : j.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have hnot1 : ¬ (fsLLevel D d K N x.val=fsLLevel D d K N i.val ∧ x.val%d ≤ i.val%d) := by
    rintro ⟨hl,hm⟩
    have he : x.val/d=i.val/d := by
      unfold fsLLevel at hl
      rw [hg] at hl
      exact fsLevel_inj hN hc hqX hqI hl
    rcases lt_or_eq_of_le hm with hlt | hmod
    · exact fs_same_row_before_absent hd hKN i x he hlt hxe
    · have h1 := Nat.div_add_mod x.val d
      have h2 := Nat.div_add_mod i.val d
      rw [he,hmod] at h1
      exact eqi (Fin.ext (h1.symm.trans h2))
  have hnot2 : ¬ (fsLLevel D d K N x.val=fsLLevel D d K N j.val ∧ j.val%d ≤ x.val%d) := by
    rintro ⟨hl,hm⟩
    have he : x.val/d=j.val/d := by
      unfold fsLLevel at hl
      rw [hg,eGroup] at hl
      exact fsLevel_inj hN hc hqX hqJ hl
    rw [fs_incoming_div hd hN] at he
    rw [emod] at hm
    exact fs_incoming_row_after_absent hd hKN i x he hm hxe
  rw [fsLRaw_lt_iff hd,fsLRaw_lt_iff hd]
  change _ ↔ fsLLevel D d K N x.val<fsLLevel D d K N j.val ∨ _
  rw [eLevel,emod] at hnot2 ⊢
  omega

/-- The diagonal conclusion survives inserting other groups or pieces, so
long as this transition has nonwrap consecutive levels in the same piece. -/
theorem fsL_diagonal_same_piece {D : FSLargeOrderData} {d K N : ℕ}
    (hd : 0<d) (hK : 0<K) (hKN : K<N) (hc : Nat.Coprime K N)
    (hk : 3≤d*K) (hn : d*K+2≤d*N) (hg : ∀ c<d,D.group c<d*N)
    (i : Fin (d*N)) (hnw : fsLLevel D d K N i.val+1<N)
    (hp : fsLPiece D d K N i.val=fsLPiece D d K N (incoming (d*K) i).val) :
    (rankPair (d*K) (fsLRank D d K N) i).1=(rankPair (d*K) (fsLRank D d K N) i).2 := by
  apply fs_diagonal_of_cut hk hn
  intro x hx
  let j := incoming (d*K) i
  have hN : 0<N := by omega
  have eg : fsLGroup D d j.val=fsLGroup D d i.val := by
    change fsLGroup D d ((i.val+d*K)%(d*N))=_
    exact fsLGroup_step hd hN
  rw [fsLKey_lt_iff hd hN hg,fsLKey_lt_iff hd hN hg,←hp,eg]
  by_cases hpiece : fsLPiece D d K N x.val=fsLPiece D d K N i.val
  · by_cases hgroup : fsLGroup D d x.val=fsLGroup D d i.val
    · have raw := fsLRaw_cut (D:=D) hd hK hKN hc i x hx hgroup hnw
      change fsLRaw D d K N x.val < fsLRaw D d K N i.val ↔ fsLRaw D d K N x.val < fsLRaw D d K N j.val at raw
      have hxi : x≠i := (mem_erase.mp hx).1
      have hxj : x≠j := by
        rw [consecutive_shadow_eq hk hn i] at hx
        exact (mem_erase.mp hx).1
      have hri : fsLRaw D d K N x.val≠fsLRaw D d K N i.val :=
        fun H=>hxi (fsLRaw_eq_of_same_group hd hN hc hgroup H)
      have hrj : fsLRaw D d K N x.val≠fsLRaw D d K N j.val :=
        fun H=>hxj (fsLRaw_eq_of_same_group hd hN hc (hgroup.trans eg.symm) H)
      have H : fsLLocal D d K N x.val<fsLLocal D d K N i.val ↔
          fsLLocal D d K N x.val<fsLLocal D d K N j.val := by
        unfold fsLLocal
        rw [hgroup,eg]
        have h1 := fsLRaw_lt (D:=D) (K:=K) (v:=x.val) hd hN
        have h2 := fsLRaw_lt (D:=D) (K:=K) (v:=i.val) hd hN
        have h3 := fsLRaw_lt (D:=D) (K:=K) (v:=j.val) hd hN
        split_ifs <;> omega
      simp only [hpiece,hgroup,lt_irrefl,false_or,true_and]
      exact H
    · simp [hgroup]
  · simp [hpiece]

end LSZTightCycles.GeneralCycle
