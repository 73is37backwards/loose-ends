module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallArithmetic
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAnchors
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallZSelect
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallEventSpacing
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSScale
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset

/-- Palette-dependent small-divisor base choices, independent of the two targets.
All values lie in the universal bounded parameter family. -/
structure FSSmallBaseData (b d K N : ℕ) (S : Finset ℕ) where
  p : FSSmallParams
  ha : p.a=0
  hb : p.b=4*fsL b+2
  hs : p.s=0
  ht : p.t=0
  ha_bound : p.a<d*N
  hb_bound : p.b<d*N
  hα_bound : p.α<d*N
  hβ_bound : p.β<d*N
  hγ_bound : p.γ<d*N
  hζ_bound : p.ζ<d*N
  hz_bound : p.z<d*N
  hoff_bound : p.off<d*N
  hα : p.α∈Icc (fsM b) (2*fsM b)
  hβ : p.β∈Icc (fsM b) (2*fsM b)
  hγ : p.γ∈Icc (fsM b) (2*fsM b)
  hζ : p.ζ∈Icc (fsM b) (2*fsM b)
  hz : p.z∈Icc (N/4) (2*(N/4))
  hH : p.α+p.β+p.z<N
  hB : p.γ+p.ζ<N
  hαsafe : d*K-p.α*K/N∉fsRankBall 5 S
  hγsafe : p.γ*K/N∉fsRankBall 5 S
  hoffsets : ∀ c∈fsSmallOffsets d N K p.α p.β p.γ p.ζ,
    p.z*K/N+c∉fsRankBall 10 S
  hspaced : fsSpaced (d*N) (fsL b) (fsSmallFixedEvents d N K (fsL b) p)

set_option maxHeartbeats 2000000 in
theorem fsSmallChooseBase {b d K N : ℕ} (h : fsSlab b (d*K))
    (hd : 2≤d) (hdM : d<fsM b) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) (S : Finset ℕ) (hS : S.card≤2^b) :
    Nonempty (FSSmallBaseData b d K N S) := by
  let L := fsL b
  let M := fsM b
  have H := fsSmall_margins h hd hdM rfl hKN hNK
  have hm := H.1
  have hN := H.2.1
  change 1000*(L+2^b+1)<M at hm
  change 1000*(d*(L+2^b+1)+M)<N at hN
  have hN0 : 0<N := by omega
  have hM : 0<M := by omega
  have h2M : 2*M<N := by omega
  have hspace : d*(4*L+2)<N := by nlinarith
  have hk : K≤d*K := by nlinarith
  have hbudget : 1000*(L+S.card+1)<M := by omega
  obtain ⟨α,β,γ,ζ,hα,hβ,hγ,hζ,hαsafe,hγsafe,hseams,hseamscard⟩ :=
    fsSmallAnchorSelect hd hKN hNK hc hk hM h2M hspace S hbudget
  have hαmax := (mem_Icc.mp hα).2
  have hβmax := (mem_Icc.mp hβ).2
  have hγmax := (mem_Icc.mp hγ).2
  have hζmax := (mem_Icc.mp hζ).2
  have hβz : β+2*(N/4)<N := by omega
  have hR := fs_R_large b h.1
  have h16 : 16*S.card≤L := by
    change 16*S.card≤2*(fsR b+2)
    omega
  let E := fsSmallSeams d N K L α β γ ζ
  have he : E.card=6 := hseamscard
  have hzbudget : E.card*(2*(2*L+1))+2*(8*(d+1)*S.card)*(2*10+1)<N/4+1 := by
    have Hs := Nat.mul_le_mul_right (d+1) h16
    have Hd := Nat.mul_le_mul_right L (show 2≤d by omega)
    have Hn : 4*(E.card*(2*(2*L+1))+2*(8*(d+1)*S.card)*(2*10+1))<N := by
      rw [he]
      nlinarith
    omega
  obtain ⟨z,hz,hzavoid,hzsafe⟩ := fsSmallZSelect (α:=α) (β:=β) (γ:=γ) (ζ:=ζ)
    (by omega : 0<d) hc hKN hNK hk hβz S E hzbudget
  let p0 : FSSmallParams := ⟨0,4*L+2,α,β,γ,ζ,z,0,0,0⟩
  have hActive : (fsSmallActiveEvents d N K p0).card≤7 := by
    rw [fsSmallActiveEvents_eq (L:=L) p0 rfl rfl]
    have Hc := card_insert_le (fsChain d N K 0 0 (β+z)) E
    change (insert (fsChain d N K 0 0 (β+z)) E).card≤7
    omega
  have hOffBudget : 7*d*(4*L+2)<N := by nlinarith
  obtain ⟨off,hoff,hoffavoid⟩ := fsNeutralWrap_off_exists (E:=fsSmallActiveEvents d N K p0)
    hActive hOffBudget
  let p : FSSmallParams := {p0 with off:=off}
  have hfixed : fsSpaced (d*N) L (fsSmallFixedEvents d N K L p) :=
    fsSmallFixedEvents_spaced p rfl rfl hd hspace hseams hzavoid hoffavoid
  have hDN : N≤d*N := by nlinarith
  have hH : α+β+z<N := by have H := (mem_Icc.mp hz).2; omega
  have hB : γ+ζ<N := by omega
  have hn : 0<d*N := by positivity
  refine ⟨⟨p,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,
    hα,hβ,hγ,hζ,hz,hH,hB,hαsafe,hγsafe,hzsafe,hfixed⟩⟩
  · exact hn
  · change 4*L+2<d*N
    have Hb : 4*L+2≤d*(4*L+2) := by nlinarith
    omega
  · change α<d*N; omega
  · change β<d*N; omega
  · change γ<d*N; omega
  · change ζ<d*N; omega
  · change z<d*N; omega
  · change off<d*N; omega

end LSZTightCycles.GeneralCycle
