module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallLayout
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallBoundaryCounts
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSInsertRankPrefix
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallTargets
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

def fsSmallCount (d N K i : ℕ) (A : List ℕ) := LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i A
def fsSmallHbase (d N K L i : ℕ) (p : FSSmallParams) :=
  fsSmallCount d N K i (fsSmallBminus d N K p)+
  fsSmallCount d N K i ((fsSmallFiller d N K L p).take p.s)+
  (if p.t  <  p.s then fsSmallCount d N K i (fsSmallBmid d N K p) else 0)
def fsSmallBbase (d N K L i : ℕ) (p : FSSmallParams) :=
  fsSmallCount d N K i (fsSmallBminus d N K p)+
  fsSmallCount d N K i ((fsSmallFiller d N K L p).take p.t)+
  (if p.s  <  p.t then fsSmallCount d N K i (fsSmallHmid d N K p) else 0)

structure FSSmallRankCert (d N K L j u : ℕ) (p : FSSmallParams) (S : Finset ℕ) : Prop where
  layout : FSSmallLayout d N K L p
  cut_ne : p.s ≠ p.t
  hj : 1 ≤ j
  hu : 1 ≤ u
  hHtarget : fsSmallHbase d N K L (fsSmallHW d N p) p+1=j
  hBtarget : fsSmallBbase d N K L (fsSmallBW d N p) p+
    fsSmallCount d N K (fsSmallBW d N p) (fsSmallBmid d N K p)=u
  hαsafe : d*K-p.α*K/N∉fsRankBall 5 S
  hγsafe : p.γ*K/N∉fsRankBall 5 S
  hjSafe : j∉fsRankBall 10 S
  hjβSafe : j+p.β*K/N∉fsRankBall 10 S
  huSafe : u∉fsRankBall 10 S
  huζSafe : u-p.ζ*K/N∉fsRankBall 10 S
  hOffset : ∀ c∈fsSmallOffsets d N K p.α p.β p.γ p.ζ,
    p.z*K/N+c∉fsRankBall 10 S

theorem fsSmallCount_bounds {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N)) :
    p.α*K/N ≤ fsSmallCount d N K i.val (fsSmallHplus d N K p) ∧
    fsSmallCount d N K i.val (fsSmallHplus d N K p) ≤ p.α*K/N+1 ∧
    p.β*K/N ≤ fsSmallCount d N K i.val (fsSmallHmid d N K p) ∧
    fsSmallCount d N K i.val (fsSmallHmid d N K p) ≤ p.β*K/N+1 ∧
    p.γ*K/N ≤ fsSmallCount d N K i.val (fsSmallBminus d N K p) ∧
    fsSmallCount d N K i.val (fsSmallBminus d N K p) ≤ p.γ*K/N+1 ∧
    p.ζ*K/N ≤ fsSmallCount d N K i.val (fsSmallBmid d N K p) ∧
    fsSmallCount d N K i.val (fsSmallBmid d N K p) ≤ p.ζ*K/N+1 := by
  unfold fsSmallCount fsSmallHplus fsSmallHmid fsSmallBminus fsSmallBmid
  rw [LSZTightCycles.ShortCycle.fsListCount_reverse,LSZTightCycles.ShortCycle.fsListCount_reverse,
    fsListCount_segment,fsListCount_segment,fsListCount_segment,fsListCount_segment]
  obtain ⟨H1,H2⟩ := fsSegment_bounds (c:=0) (a:=fsSmallHphase N K p) (m:=p.α) h.hN h.hKN (by have := h.hd; omega) i.isLt
  obtain ⟨H3,H4⟩ := fsSegment_bounds (c:=0) (a:=fsSmallHphase N K p+p.α*K) (m:=p.β) h.hN h.hKN (by have := h.hd; omega) i.isLt
  obtain ⟨B1,B2⟩ := fsSegment_bounds (c:=1) (a:=fsSmallBphase N K p) (m:=p.γ) h.hN h.hKN (by have := h.hd; omega) i.isLt
  obtain ⟨B3,B4⟩ := fsSegment_bounds (c:=1) (a:=fsSmallBphase N K p+p.γ*K) (m:=p.ζ) h.hN h.hKN (by have := h.hd; omega) i.isLt
  exact ⟨H1,H2,H3,H4,B1,B2,B3,B4⟩

theorem fsSmallHbase_gap {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i i' : Fin (d*N)) :
    fsSmallHbase d N K L i.val p ≤ fsSmallHbase d N K L i'.val p+6 ∧
      fsSmallHbase d N K L i'.val p ≤ fsSmallHbase d N K L i.val p+6 := by
  obtain ⟨_,_,_,_,A1,A2,A3,A4⟩ := fsSmallCount_bounds h i
  obtain ⟨_,_,_,_,B1,B2,B3,B4⟩ := fsSmallCount_bounds h i'
  have H := fsGap_smallFiller p h.hd h.hN h.hKN i.isLt i'.isLt (L:=L) (t:=p.s)
  unfold fsGap at H
  unfold fsSmallHbase
  change fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take p.s)  ≤
    fsSmallCount d N K i'.val ((fsSmallFiller d N K L p).take p.s)+4 ∧
    fsSmallCount d N K i'.val ((fsSmallFiller d N K L p).take p.s)  ≤
    fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take p.s)+4 at H
  split_ifs  <;> omega

theorem fsSmallBbase_gap {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i i' : Fin (d*N)) :
    fsSmallBbase d N K L i.val p ≤ fsSmallBbase d N K L i'.val p+6 ∧
      fsSmallBbase d N K L i'.val p ≤ fsSmallBbase d N K L i.val p+6 := by
  obtain ⟨_,_,A1,A2,A3,A4,_,_⟩ := fsSmallCount_bounds h i
  obtain ⟨_,_,B1,B2,B3,B4,_,_⟩ := fsSmallCount_bounds h i'
  have H := fsGap_smallFiller p h.hd h.hN h.hKN i.isLt i'.isLt (L:=L) (t:=p.t)
  unfold fsGap at H
  unfold fsSmallBbase
  change fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take p.t)  ≤
    fsSmallCount d N K i'.val ((fsSmallFiller d N K L p).take p.t)+4 ∧
    fsSmallCount d N K i'.val ((fsSmallFiller d N K L p).take p.t)  ≤
    fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take p.t)+4 at H
  split_ifs  <;> omega

theorem fsSmallHbase_target_gap {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N)) :
    fsSmallHbase d N K L i.val p+1 ≤ j+6 ∧
      j ≤ fsSmallHbase d N K L i.val p+1+6 := by
  let i' : Fin (d*N) := ⟨fsSmallHW d N p,Nat.mod_lt _ (Nat.mul_pos (by have := h.layout.hd; omega) h.layout.hN)⟩
  have H := fsSmallHbase_gap h.layout i i'
  change _ ≤ fsSmallHbase d N K L (fsSmallHW d N p) p+6 ∧
    fsSmallHbase d N K L (fsSmallHW d N p) p ≤ _+6 at H
  have Htarget := h.hHtarget
  omega

theorem fsSmallBbase_target_gap {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N)) :
    fsSmallBbase d N K L i.val p+fsSmallCount d N K i.val (fsSmallBmid d N K p) ≤ u+7 ∧
    u ≤ fsSmallBbase d N K L i.val p+fsSmallCount d N K i.val (fsSmallBmid d N K p)+7 := by
  let i' : Fin (d*N) := ⟨fsSmallBW d N p,Nat.mod_lt _ (Nat.mul_pos (by have := h.layout.hd; omega) h.layout.hN)⟩
  have H := fsSmallBbase_gap h.layout i i'
  change _ ≤ fsSmallBbase d N K L (fsSmallBW d N p) p+6 ∧
    fsSmallBbase d N K L (fsSmallBW d N p) p ≤ _+6 at H
  obtain ⟨_,_,_,_,_,_,A1,A2⟩ := fsSmallCount_bounds h.layout i
  obtain ⟨_,_,_,_,_,_,B1,B2⟩ := fsSmallCount_bounds h.layout i'
  change p.ζ*K/N ≤ fsSmallCount d N K (fsSmallBW d N p) (fsSmallBmid d N K p) at B1
  change fsSmallCount d N K (fsSmallBW d N p) (fsSmallBmid d N K p) ≤ p.ζ*K/N+1 at B2
  have Htarget := h.hBtarget
  omega

theorem fsSmallRankCount_filler {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (v i : Fin (d*N)) (q : ℕ)
    (hq : q < (fsSmallFiller d N K L p).length) (hv : (fsSmallFiller d N K L p)[q]=v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v=
      fsSmallCount d N K i.val (fsSmallBminus d N K p)+
      fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take q)+
      (if p.s ≤ q then fsSmallCount d N K i.val (fsSmallHmid d N K p) else 0)+
      (if p.t ≤ q then fsSmallCount d N K i.val (fsSmallBmid d N K p) else 0) :=
  fsInsertTwo_filler_rankCount (by have := h.hn; omega) _ _ _ _ _ _ _ q
    h.hs'.le h.ht'.le hq v i hv h.order_spec.1 h.order_spec.2.2

theorem fsSmallRankCount_Hmid {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (v i : Fin (d*N)) (q : ℕ)
    (hq : q < (fsSmallHmid d N K p).length) (hv : (fsSmallHmid d N K p)[q]=v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v=
      fsSmallHbase d N K L i.val p+fsSmallCount d N K i.val ((fsSmallHmid d N K p).take q) := by
  have H := fsInsertTwo_X_rankCount (by have := h.hn; omega : d*K ≤ d*N)
    (fsSmallBminus d N K p) (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) (fsSmallHplus d N K p)
    p.s p.t q h.hs'.le h.ht'.le hq v i hv h.order_spec.1 h.order_spec.2.2
  unfold fsSmallHbase fsSmallCount fsSmallOrder
  rw [H]
  omega

theorem fsSmallRankCount_Bmid {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N)) (q : ℕ)
    (hq : q < (fsSmallBmid d N K p).length) (hv : (fsSmallBmid d N K p)[q]=v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v=
      fsSmallBbase d N K L i.val p+fsSmallCount d N K i.val ((fsSmallBmid d N K p).take q) := by
  have H := fsInsertTwo_Y_rankCount (by have := h.layout.hn; omega : d*K ≤ d*N)
    (fsSmallBminus d N K p) (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) (fsSmallHplus d N K p)
    p.s p.t q h.layout.hs'.le h.layout.ht'.le hq v i hv h.layout.order_spec.1 h.layout.order_spec.2.2
  unfold fsSmallBbase fsSmallCount fsSmallOrder
  rw [H]
  have hne := h.cut_ne
  by_cases hs : p.s < p.t
  · simp only [ite_eq_left hs,ite_eq_left hs.le]
    omega
  · have hs' : ¬p.s≤p.t := by omega
    simp only [ite_eq_right hs,ite_eq_right hs']
    omega

end LSZTightCycles.GeneralCycle
