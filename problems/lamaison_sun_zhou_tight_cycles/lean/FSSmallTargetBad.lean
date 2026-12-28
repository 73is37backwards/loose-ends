module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallTargets
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallGoodTargets
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset

/-- Boolean flag records the relative order j<u. Offsets are independent of
the other target once this flag is fixed. -/
def fsSmallHOffset (d N K : ℕ) (p : FSSmallParams) (f : Bool) :=
  1+LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallBminus d N K p)+
    (if f then 0 else LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallBmid d N K p))

def fsSmallBOffset (d N K : ℕ) (p : FSSmallParams) (f : Bool) :=
  LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallBminus d N K p)+
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallBmid d N K p)+
    (if f then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallHmid d N K p) else 0)

noncomputable def fsSmallHMap (d N K L : ℕ) (p : FSSmallParams) (f : Bool) (j : ℕ) :=
  fsCutPred (fsSmallFiller d N K L p)
    (fsSmallCut (fsSmallWindowPred d N K (fsSmallHW d N p)) (fsSmallFiller d N K L p)
      (j-fsSmallHOffset d N K p f))

noncomputable def fsSmallBMap (d N K L : ℕ) (p : FSSmallParams) (f : Bool) (u : ℕ) :=
  fsCutPred (fsSmallFiller d N K L p)
    (fsSmallCut (fsSmallWindowPred d N K (fsSmallBW d N p)) (fsSmallFiller d N K L p)
      (u-fsSmallBOffset d N K p f))

theorem fsSmallOffset_actual {d N K j u : ℕ} (p : FSSmallParams) (hne : j≠u) :
    fsSmallCH d N K p j u=j-fsSmallHOffset d N K p (decide (j<u)) ∧
    fsSmallCB d N K p j u=u-fsSmallBOffset d N K p (decide (j<u)) := by
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have H : ¬ (u<j) := by omega
    simp [fsSmallCH,fsSmallCB,fsSmallHOffset,fsSmallBOffset,hlt,H]
    omega
  · have H : ¬ (j<u) := by omega
    simp [fsSmallCH,fsSmallCB,fsSmallHOffset,fsSmallBOffset,hgt,H]
    omega

theorem fsSmallFiller_spec {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hK : Nat.Coprime K N)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N) :
    (fsSmallFiller d N K L p).Nodup ∧ ∀ v∈fsSmallFiller d N K L p,v<d*N := by
  obtain ⟨hnd,_,hb⟩ := fsSmallOrder_spec p hd hN hK hH hB (L:=L)
  have HP := fsInsertTwo_perm (fsSmallFiller d N K L p) (fsSmallHmid d N K p)
    (fsSmallBmid d N K p) p.s p.t
  have H := HP.nodup_iff.mp (by
    exact hnd.of_append_left.of_append_right)
  refine ⟨H.of_append_left.of_append_left,?_⟩
  intro v hv
  apply hb
  unfold fsSmallOrder
  apply List.mem_append_left
  apply List.mem_append_right
  exact HP.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hv))

theorem fsSmallOffset_bound (d N K M : ℕ) (p : FSSmallParams)
    (hβ : p.β≤2*M) (hγ : p.γ≤2*M) (hζ : p.ζ≤2*M) (f : Bool) :
    fsSmallHOffset d N K p f≤6*M+1 ∧ fsSmallBOffset d N K p f≤6*M := by
  obtain ⟨_,_,HH1,HH2⟩ := fsSmallSpecial_counts d N K (fsSmallHW d N p) p
  obtain ⟨_,HB1,HB2,HB3⟩ := fsSmallSpecial_counts d N K (fsSmallBW d N p) p
  cases f <;> simp [fsSmallHOffset,fsSmallBOffset] <;> omega

theorem fsSmallCutMap_spec {n k M : ℕ} (F : List ℕ)
    (hnd : F.Nodup) (hb : ∀ v∈F,v<n)
    (pred : ℕ→Bool) (offset : ℕ)
    (hoff : offset≤6*M+1) (hfull : k-8*M≤LSZTightCycles.GeneralCycle.fsListCount pred F) (hM : 0<M) :
    Set.InjOn (fun j=>fsCutPred F (fsSmallCut pred F (j-offset))) (Icc (20*M) (k-20*M)) ∧
      ∀ j∈Icc (20*M) (k-20*M), fsCutPred F (fsSmallCut pred F (j-offset))<n := by
  have hmargin : ∀ j∈Icc (20*M) (k-20*M), 0<j-offset ∧ j-offset<LSZTightCycles.GeneralCycle.fsListCount pred F := by
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    omega
  constructor
  · intro j hj u hu he
    have H := hmargin j hj
    have H' := hmargin u hu
    have he' := fsCutPred_target_inj pred F hnd H.1 H.2 H'.1 H'.2 he
    omega
  · intro j hj
    have H := hmargin j hj
    have HI := fsSmallCut_interior pred F _ H.1 H.2
    exact hb _ (fsCutPred_mem HI.1 HI.2.le)

theorem fsSmallMaps_spec {d N K L M : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hc : Nat.Coprime K N) (hM : 0<M)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N)
    (hα : p.α≤2*M) (hβ : p.β≤2*M) (hγ : p.γ≤2*M) (hζ : p.ζ≤2*M) (f : Bool) :
    Set.InjOn (fsSmallHMap d N K L p f) (Icc (20*M) (d*K-20*M)) ∧
    Set.InjOn (fsSmallBMap d N K L p f) (Icc (20*M) (d*K-20*M)) ∧
    (∀ j∈Icc (20*M) (d*K-20*M), fsSmallHMap d N K L p f j<d*N) ∧
    (∀ j∈Icc (20*M) (d*K-20*M), fsSmallBMap d N K L p f j<d*N) := by
  have hn : 0<d*N := Nat.mul_pos (by omega) hN
  have hi : fsSmallHW d N p<d*N := Nat.mod_lt _ hn
  have hi' : fsSmallBW d N p<d*N := Nat.mod_lt _ hn
  have FH := fsSmallFiller_count p hd hN hKN hi hH hB (L:=L)
  have FB := fsSmallFiller_count p hd hN hKN hi' hH hB (L:=L)
  have hF := fsSmallFiller_spec p hd hN hc hH hB (L:=L)
  have HO := fsSmallOffset_bound d N K M p hβ hγ hζ f
  have HH := fsSmallCutMap_spec (M:=M) (k:=d*K) _ hF.1 hF.2
    (fsSmallWindowPred d N K (fsSmallHW d N p)) _ HO.1
    (by change d*K-8*M≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallFiller d N K L p); omega) hM
  have HB := fsSmallCutMap_spec (M:=M) (k:=d*K) _ hF.1 hF.2
    (fsSmallWindowPred d N K (fsSmallBW d N p)) _ (show fsSmallBOffset d N K p f≤6*M+1 by omega)
    (by change d*K-8*M≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallFiller d N K L p); omega) hM
  exact ⟨HH.1,HB.1,HH.2,HB.2⟩

theorem fsSmallTargetBad {d N K L M βf ζf : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hc : Nat.Coprime K N)
    (hM : 1≤M) (hkM : 40*M+1≤d*K) (hR : 2*L<d*N)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N)
    (hα : p.α≤2*M) (hβ : p.β≤2*M) (hγ : p.γ≤2*M) (hζ : p.ζ≤2*M)
    (hβf : βf≤2*M) (hζf : ζf≤2*M)
    (S E : Finset ℕ) (hE : E.card≤d+7) :
    ∃ Bad : Finset (ℕ×ℕ), Bad.card≤10000*(d*K)*(M+d*(L+S.card+1)) ∧
      ∀ j∈Icc 1 (d*K),∀ u∈Icc 1 (d*K),(j,u)∉Bad →
        20*M≤j ∧ j+20*M≤d*K ∧ 20*M≤u ∧ u+20*M≤d*K ∧
        (j+20*M≤u ∨ u+20*M≤j) ∧
        j∉fsRankBall 10 S ∧ j+βf∉fsRankBall 10 S ∧
        u∉fsRankBall 10 S ∧ u-ζf∉fsRankBall 10 S ∧
        let F := fsSmallFiller d N K L p
        let s := fsSmallHCut d N K L p j u
        let t := fsSmallBCut d N K L p j u
        fsCutPred F s∉fsManyCyclicBalls (d*N) (2*L) E ∧
        fsCutPred F t∉fsManyCyclicBalls (d*N) (2*L) E ∧
        fsCutPred F s∉fsCyclicBall (d*N) (2*L) (fsCutPred F t) ∧
        0<s ∧ s<F.length ∧ 0<t ∧ t<F.length ∧
        (j<u → s<t) ∧ (u<j → t<s) ∧
        LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take s)=fsSmallCH d N K p j u ∧
        LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take t)=fsSmallCB d N K p j u := by
  have H := fun f => fsSmallMaps_spec p hd hN hKN hc (show 0<M by omega)
    hH hB hα hβ hγ hζ f (L:=L)
  obtain ⟨Bad,hBad,hGood⟩ := fsSmallGoodTargets hd hM hkM hβf hζf hR S E hE
    (fsSmallHMap d N K L p) (fsSmallBMap d N K L p)
    (fun f => (H f).1) (fun f => (H f).2.1) (fun f => (H f).2.2.1) (fun f => (H f).2.2.2)
  refine ⟨Bad,hBad,?_⟩
  intro j hj u hu hnot
  obtain ⟨hj0,hj1,hu0,hu1,hsep,hjr,hjβ,hur,huζ,hmap⟩ := hGood j hj u hu hnot
  have hne : j≠u := by omega
  have hoff := fsSmallOffset_actual p hne (d:=d) (N:=N) (K:=K)
  have hmap' := hmap (decide (j<u))
  unfold fsSmallHMap fsSmallBMap at hmap'
  rw [←hoff.1,←hoff.2] at hmap'
  have Hcut := fsSmallCuts_order p hd hN hKN (show 0<M by omega) hH hB hα hβ hγ hζ
    hj0 hu0 hj1 hu1 hsep (L:=L)
  exact ⟨hj0,hj1,hu0,hu1,hsep,hjr,hjβ,hur,huζ,hmap'.1,hmap'.2.1,hmap'.2.2,Hcut⟩

end LSZTightCycles.GeneralCycle
