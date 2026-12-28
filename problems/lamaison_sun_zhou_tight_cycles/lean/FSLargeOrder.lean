module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeKey
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeLevel
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainGeometry
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

/-- A residue-class group has a common phase and a common orientation. Each
vertex may be assigned to an absolute piece; within one piece and group its
local order is the standard descending class-priority cyclic level order. -/
structure FSLargeOrderData where
  group : ℕ → ℕ
  phase : ℕ → ℕ
  reflect : ℕ → Bool
  piece : ℕ → ℕ → ℕ

noncomputable def fsLGroup (D : FSLargeOrderData) (d v : ℕ) := D.group (v%d)
noncomputable def fsLLevel (D : FSLargeOrderData) (d K N v : ℕ) :=
  fsLevel K N (D.phase (fsLGroup D d v)) (v/d)
noncomputable def fsLRaw (D : FSLargeOrderData) (d K N v : ℕ) :=
  d*fsLLevel D d K N v+(d-1-v%d)
noncomputable def fsLLocal (D : FSLargeOrderData) (d K N v : ℕ) :=
  if D.reflect (fsLGroup D d v) then d*N-1-fsLRaw D d K N v else fsLRaw D d K N v
noncomputable def fsLPiece (D : FSLargeOrderData) (d K N v : ℕ) :=
  D.piece (fsLGroup D d v) (fsLLocal D d K N v)
noncomputable def fsLInner (D : FSLargeOrderData) (d K N v : ℕ) :=
  fsBlockKey (d*N) (fsLGroup D d) (fsLLocal D d K N) v
noncomputable def fsLKey (D : FSLargeOrderData) (d K N v : ℕ) :=
  fsBlockKey ((d*N)*(d*N)) (fsLPiece D d K N) (fsLInner D d K N) v
noncomputable def fsLRank (D : FSLargeOrderData) (d K N : ℕ) :=
  fsKeyRank (d*N) (fsLKey D d K N)

theorem fsLRaw_lt {D : FSLargeOrderData} {d K N v : ℕ} (hd : 0<d) (hN : 0<N) :
    fsLRaw D d K N v<d*N := by
  have h := fsLevel_bound (K:=K) (N:=N) (phase:=D.phase (fsLGroup D d v)) (q:=v/d) hN
  have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at H
  unfold fsLRaw fsLLevel
  omega

theorem fsLLocal_lt {D : FSLargeOrderData} {d K N v : ℕ} (hd : 0<d) (hN : 0<N) :
    fsLLocal D d K N v<d*N := by
  have h := fsLRaw_lt (D:=D) (K:=K) (v:=v) hd hN
  unfold fsLLocal
  split <;> omega

theorem fsLInner_lt {D : FSLargeOrderData} {d K N v : ℕ} (hd : 0<d) (hN : 0<N)
    (hg : fsLGroup D d v<d*N) : fsLInner D d K N v<(d*N)*(d*N) := by
  have H := Nat.mul_le_mul_left (d*N) (Nat.succ_le_of_lt hg)
  rw [Nat.mul_succ] at H
  have h := fsLLocal_lt (D:=D) (K:=K) (v:=v) hd hN
  unfold fsLInner fsBlockKey
  omega

theorem fsLRaw_mod {D : FSLargeOrderData} {d K N v : ℕ} (hd : 0<d) :
    fsLRaw D d K N v%d=d-1-v%d := by
  unfold fsLRaw
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem fsLRaw_div {D : FSLargeOrderData} {d K N v : ℕ} (hd : 0<d) :
    fsLRaw D d K N v/d=fsLLevel D d K N v := by
  unfold fsLRaw
  rw [Nat.mul_add_div hd,Nat.div_eq_of_lt (by omega),Nat.add_zero]

theorem fsLKey_injective {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N)
    (hc : Nat.Coprime K N) (hg : ∀ c<d,D.group c<d*N) :
    Function.Injective (fun i : Fin (d*N) => fsLKey D d K N i.val) := by
  intro a b h
  have ga := hg _ (Nat.mod_lt a.val hd)
  have gb := hg _ (Nat.mod_lt b.val hd)
  have ha := fsLInner_lt (D:=D) (K:=K) (v:=a.val) hd hN ga
  have hb := fsLInner_lt (D:=D) (K:=K) (v:=b.val) hd hN gb
  have H := (fsBlockKey_inj ha hb h).2
  have H' := fsBlockKey_inj (fsLLocal_lt (D:=D) (K:=K) (v:=a.val) hd hN)
    (fsLLocal_lt (D:=D) (K:=K) (v:=b.val) hd hN) H
  have eG : fsLGroup D d a.val=fsLGroup D d b.val := H'.1
  have eL : fsLLocal D d K N a.val=fsLLocal D d K N b.val := H'.2
  have eR : fsLRaw D d K N a.val=fsLRaw D d K N b.val := by
    unfold fsLLocal at eL
    rw [eG] at eL
    have aR := fsLRaw_lt (D:=D) (K:=K) (v:=a.val) hd hN
    have bR := fsLRaw_lt (D:=D) (K:=K) (v:=b.val) hd hN
    split_ifs at eL <;> omega
  have hm := congrArg (· % d) eR
  rw [fsLRaw_mod hd,fsLRaw_mod hd] at hm
  have ec : a.val%d=b.val%d := by have H := Nat.mod_lt a.val hd; have J := Nat.mod_lt b.val hd; omega
  have H := congrArg (· /d) eR
  rw [fsLRaw_div hd,fsLRaw_div hd] at H
  unfold fsLLevel at H
  rw [eG] at H
  have aq : a.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have bq : b.val/d<N := (Nat.div_lt_iff_lt_mul hd).mpr (by simp [mul_comm])
  have eq := fsLevel_inj hN hc aq bq H
  apply Fin.ext
  have e1 := Nat.div_add_mod a.val d
  have e2 := Nat.div_add_mod b.val d
  rw [eq,ec] at e1
  exact e1.symm.trans e2

theorem fsLRank_order {D : FSLargeOrderData} {d K N : ℕ} (hd : 0<d) (hN : 0<N)
    (hc : Nat.Coprime K N) (hg : ∀ c<d,D.group c<d*N) :
    RankOrder (d*N) (fsLRank D d K N) := fsKeyRank_order (fsLKey_injective hd hN hc hg)

theorem fsLKey_lt_iff {D : FSLargeOrderData} {d K N a b : ℕ} (hd : 0<d) (hN : 0<N)
    (hg : ∀ c<d,D.group c<d*N) : fsLKey D d K N a<fsLKey D d K N b ↔
      fsLPiece D d K N a<fsLPiece D d K N b ∨
      (fsLPiece D d K N a=fsLPiece D d K N b ∧
        (fsLGroup D d a<fsLGroup D d b ∨
          (fsLGroup D d a=fsLGroup D d b ∧ fsLLocal D d K N a<fsLLocal D d K N b))) := by
  unfold fsLKey
  rw [fsBlockKey_lt (fsLInner_lt hd hN (hg _ (Nat.mod_lt a hd)))
    (fsLInner_lt hd hN (hg _ (Nat.mod_lt b hd)))]
  unfold fsLInner
  rw [fsBlockKey_lt (fsLLocal_lt hd hN) (fsLLocal_lt hd hN)]

theorem fsLRaw_lt_iff {D : FSLargeOrderData} {d K N a b : ℕ} (hd : 0<d) :
    fsLRaw D d K N a<fsLRaw D d K N b ↔
      fsLLevel D d K N a<fsLLevel D d K N b ∨
        (fsLLevel D d K N a=fsLLevel D d K N b ∧ b%d<a%d) := by
  change fsBlockKey d (fsLLevel D d K N) (fun v=>d-1-v%d) a <
      fsBlockKey d (fsLLevel D d K N) (fun v=>d-1-v%d) b ↔ _
  have ha : d-1-a%d<d := by omega
  have hb : d-1-b%d<d := by omega
  rw [fsBlockKey_lt (A:=fsLLevel D d K N) (B:=fun v=>d-1-v%d) (a:=a) (b:=b) ha hb]
  have hh := Nat.mod_lt a hd
  have hj := Nat.mod_lt b hd
  omega

theorem fsLGroup_step {D : FSLargeOrderData} {d K N v : ℕ} (_hd : 0<d) (_hN : 0<N) :
    fsLGroup D d ((v+d*K)%(d*N))=fsLGroup D d v := by
  have H : ((v+d*K)%(d*N))%d=v%d := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d N),Nat.add_mul_mod_self_left]
  unfold fsLGroup
  rw [H]

theorem fsLLevel_step {D : FSLargeOrderData} {d K N v : ℕ} (hd : 0<d) (hN : 1<N)
    (hc : Nat.Coprime K N) : fsLLevel D d K N ((v+d*K)%(d*N))=(fsLLevel D d K N v+1)%N := by
  have h : v%d<d := Nat.mod_lt _ hd
  have H : v+d*K=d*(v/d+K)+v%d := by
    rw [Nat.mul_add]
    have he := Nat.div_add_mod v d
    omega
  have J : ((v+d*K)%(d*N))/d=(v/d+K)%N := by
    rw [H,fs_mul_mod_add (by omega : 0<N) h,Nat.mul_add_div hd,Nat.div_eq_of_lt h,Nat.add_zero]
  unfold fsLLevel
  rw [fsLGroup_step hd (by omega),J,fsLevel_step hN hc]

end LSZTightCycles.GeneralCycle
