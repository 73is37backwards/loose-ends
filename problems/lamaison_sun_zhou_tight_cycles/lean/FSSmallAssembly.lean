module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallFamily
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallChooseBase
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallTargetBad
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallRankBounds
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

/-- All rank and spacing data supplied to the final symbolic tape proof.
This is constructed below from the explicit base and target selectors. -/
def fsSmallCertSpaced (d N K L : ℕ) (p : FSSmallParams) : Prop :=
  fsSpaced (d*N) L (fsSmallFixedEvents d N K L p) ∧
  fsCutPred (fsSmallFiller d N K L p) p.s∉
    fsManyCyclicBalls (d*N) (2*L) (fsSmallFixedEvents d N K L p) ∧
  fsCutPred (fsSmallFiller d N K L p) p.t∉
    fsManyCyclicBalls (d*N) (2*L) (fsSmallFixedEvents d N K L p) ∧
  fsCutPred (fsSmallFiller d N K L p) p.s∉
    fsCyclicBall (d*N) (2*L) (fsCutPred (fsSmallFiller d N K L p) p.t)

set_option maxHeartbeats 2500000 in
theorem fsSmallCertifiedTargets {b d K N : ℕ} (h : fsSlab b (d*K))
    (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (S : Finset ℕ) (hS : S.card≤2^b) :
    ∃ B : Finset (ℕ×ℕ), B.card≤10000*(d*K)*(fsM b+d*(fsL b+S.card+1)) ∧
      ∀ j u,1≤j → j≤d*K → 1≤u → u≤d*K → (j,u)∉B →
        ∃ p : FSSmallParams, fsSmallBounded (d*N) p ∧
          FSSmallRankCert d N K (fsL b) j u p S ∧ fsSmallCertSpaced d N K (fsL b) p := by
  let L := fsL b
  let M := fsM b
  have H := fsSmall_margins h hd hdM rfl hKN hNK
  have hm := H.1
  have hNbig := H.2.1
  have hKbig := H.2.2.2
  change 1000*(L+2^b+1)<M at hm
  change 1000*(d*(L+2^b+1)+M)<N at hNbig
  change 1000*(M+d*(L+2^b+1))<d*K at hKbig
  have hN : 0<N := by omega
  have hM : 1≤M := by omega
  have hn : d*K+2≤d*N := by
    have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hKN)
    rw [Nat.mul_succ] at H
    omega
  have hk : 3≤d*K := by have H := fs_k_large h;omega
  have hR : 2*L<d*N := by
    have H : L≤d*L := by nlinarith
    have H' : N≤d*N := by nlinarith
    nlinarith
  obtain ⟨P⟩ := fsSmallChooseBase h hd hdM hKN hNK hc S hS
  let p := P.p
  have hα : p.α≤2*M := (mem_Icc.mp P.hα).2
  have hβ : p.β≤2*M := (mem_Icc.mp P.hβ).2
  have hγ : p.γ≤2*M := (mem_Icc.mp P.hγ).2
  have hζ : p.ζ≤2*M := (mem_Icc.mp P.hζ).2
  have hβf : p.β*K/N≤2*M := by
    apply (Nat.div_le_iff_le_mul hN).mpr
    have H := (Nat.mul_le_mul_left p.β hKN.le).trans (Nat.mul_le_mul_right N hβ)
    omega
  have hζf : p.ζ*K/N≤2*M := by
    apply (Nat.div_le_iff_le_mul hN).mpr
    have H := (Nat.mul_le_mul_left p.ζ hKN.le).trans (Nat.mul_le_mul_right N hζ)
    omega
  obtain ⟨B,hB,hcover⟩ := fsSmallTargetBad (L:=L) (M:=M) p hd hN hKN hc hM
    (by omega) hR P.hH.le P.hB.le hα hβ hγ hζ hβf hζf S
    (fsSmallFixedEvents d N K L p) (fsSmallFixedEvents_card d N K L p)
  refine ⟨B,hB,?_⟩
  intro j u hj hj' hu hu' hnot
  obtain ⟨hj0,hj1,hu0,hu1,hsep,hjr,hjβ,hur,huζ,havoidH,havoidB,havoidHB,
      hs,hs',ht,ht',hju,huj,hsc,htc⟩ :=
    hcover j (mem_Icc.mpr ⟨hj,hj'⟩) u (mem_Icc.mpr ⟨hu,hu'⟩) hnot
  let q : FSSmallParams := {p with s:=fsSmallHCut d N K L p j u,t:=fsSmallBCut d N K L p j u}
  have hF : fsSmallFiller d N K L q=fsSmallFiller d N K L p := rfl
  have hFixed : fsSmallFixedEvents d N K L q=fsSmallFixedEvents d N K L p := rfl
  have hH : q.α+q.β+q.z<N := P.hH
  have hB' : q.γ+q.ζ<N := P.hB
  have hqa : 2≤q.α := by have H := (mem_Icc.mp P.hα).1;change M≤p.α at H;change 2≤p.α;omega
  have hqb : 2≤q.β := by have H := (mem_Icc.mp P.hβ).1;change M≤p.β at H;change 2≤p.β;omega
  have hqg : 2≤q.γ := by have H := (mem_Icc.mp P.hγ).1;change M≤p.γ at H;change 2≤p.γ;omega
  have hqzeta : 2≤q.ζ := by have H := (mem_Icc.mp P.hζ).1;change M≤p.ζ at H;change 2≤p.ζ;omega
  have hqz : 0<q.z := by have H := (mem_Icc.mp P.hz).1;change N/4≤p.z at H; change 0<p.z;omega
  have hLayout : FSSmallLayout d N K L q :=
    ⟨hd,hN,hKN,hc,hn,hk,hqa,hqb,hqg,hqzeta,hqz,hH,hB',hs,ht,
      by rw [hF];exact hs',by rw [hF];exact ht'⟩
  have hne : q.s≠q.t := by
    change fsSmallHCut d N K L p j u≠fsSmallBCut d N K L p j u
    rcases hsep with H|H
    · exact ne_of_lt (hju (by omega))
    · exact ne_of_gt (huj (by omega))
  have hHtarget : fsSmallHbase d N K L (fsSmallHW d N q) q+1=j := by
    unfold fsSmallHbase fsSmallCount
    change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallBminus d N K p)+
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) ((fsSmallFiller d N K L p).take q.s)+
      (if q.t<q.s then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallBmid d N K p) else 0)+1=j
    rw [show q.s=fsSmallHCut d N K L p j u by rfl,hsc]
    unfold fsSmallCH
    have C := fsSmallSpecial_counts d N K (fsSmallHW d N p) p
    rcases hsep with H|H
    · have hlt : j<u := by omega
      have ht' : ¬q.t<q.s := by exact not_lt_of_ge (hju hlt).le
      rw [ite_eq_right ht',ite_eq_right (not_lt_of_ge hlt.le)]
      omega
    · have hlt : u<j := by omega
      have ht' : q.t<q.s := huj hlt
      rw [ite_eq_left ht',ite_eq_left hlt]
      omega
  have hBtarget : fsSmallBbase d N K L (fsSmallBW d N q) q+
      fsSmallCount d N K (fsSmallBW d N q) (fsSmallBmid d N K q)=u := by
    unfold fsSmallBbase fsSmallCount
    change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallBminus d N K p)+
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) ((fsSmallFiller d N K L p).take q.t)+
      (if q.s<q.t then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallHmid d N K p) else 0)+
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallBmid d N K p)=u
    rw [show q.t=fsSmallBCut d N K L p j u by rfl,htc]
    unfold fsSmallCB
    have C := fsSmallSpecial_counts d N K (fsSmallBW d N p) p
    rcases hsep with H|H
    · have hlt : j<u := by omega
      have hs' : q.s<q.t := hju hlt
      rw [ite_eq_left hs',ite_eq_left hlt]
      omega
    · have hlt : u<j := by omega
      have hs' : ¬q.s<q.t := by exact not_lt_of_ge (huj hlt).le
      rw [ite_eq_right hs',ite_eq_right (not_lt_of_ge hlt.le)]
      omega
  have hCuts := fsSmallLayout_cuts_bound hLayout
  have hBound : fsSmallBounded (d*N) q :=
    ⟨P.ha_bound,P.hb_bound,P.hα_bound,P.hβ_bound,P.hγ_bound,P.hζ_bound,
      P.hz_bound,P.hoff_bound,hCuts.1,hCuts.2⟩
  have hCert : FSSmallRankCert d N K L j u q S :=
    ⟨hLayout,hne,hj,hu,hHtarget,hBtarget,P.hαsafe,P.hγsafe,hjr,hjβ,hur,huζ,P.hoffsets⟩
  exact ⟨q,hBound,hCert,P.hspaced,havoidH,havoidB,havoidHB⟩

noncomputable def fsSmallFamily_fromCert {b d K N : ℕ} (h : fsSlab b (d*K))
    (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K) (hc : Nat.Coprime K N)
    (good : ∀ (S G tiny : Finset ℕ) (j u : ℕ) (p : FSSmallParams),
      FSSmallRankCert d N K (fsL b) j u p S → fsSmallCertSpaced d N K (fsL b) p →
      fsGoodTape (d*K) (fsL b) S G tiny j u
        (tape (d*N) (d*K) (fsRank (fsSmallOrder d N K (fsL b) p)))) :
    FullTapeFamily b (d*N) (d*K) :=
  fsSmallFamily_fromCover h hd hdM hKN hNK (by
    intro S G tiny hS _ _
    obtain ⟨B,hB,hcover⟩ := fsSmallCertifiedTargets h hd hdM hKN hNK hc S hS
    refine ⟨B,hB,?_⟩
    intro j u hj hj' hu hu' hnot
    obtain ⟨p,hp,hcert,hspace⟩ := hcover j u hj hj' hu hu' hnot
    exact ⟨p,hp,hcert.layout,good S G tiny j u p hcert hspace⟩)

end LSZTightCycles.GeneralCycle
