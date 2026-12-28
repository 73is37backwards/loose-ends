module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallPrefix
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle

def fsSmallHA (d N : ℕ) (p : FSSmallParams) := fsPhys d N 0 p.a
def fsSmallBA (d N : ℕ) (p : FSSmallParams) := fsPhys d N 1 p.b
def fsSmallHW (d N : ℕ) (p : FSSmallParams) := (fsSmallHA d N p+1)%(d*N)
def fsSmallBW (d N : ℕ) (p : FSSmallParams) := (fsSmallBA d N p+1)%(d*N)

def fsSmallCH (d N K : ℕ) (p : FSSmallParams) (j u : ℕ) :=
  j-1-LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallBminus d N K p)-
    (if u<j then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallBmid d N K p) else 0)

def fsSmallCB (d N K : ℕ) (p : FSSmallParams) (j u : ℕ) :=
  u-LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallBminus d N K p)-
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallBmid d N K p)-
    (if j<u then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallHmid d N K p) else 0)

def fsSmallWindowPred (d N K i : ℕ) : ℕ→Bool :=
  fun v=>decide (fsInWindow (d*N) (d*K) i v)

noncomputable def fsSmallHCut (d N K L : ℕ) (p : FSSmallParams) (j u : ℕ) :=
  fsSmallCut (fsSmallWindowPred d N K (fsSmallHW d N p)) (fsSmallFiller d N K L p) (fsSmallCH d N K p j u)
noncomputable def fsSmallBCut (d N K L : ℕ) (p : FSSmallParams) (j u : ℕ) :=
  fsSmallCut (fsSmallWindowPred d N K (fsSmallBW d N p)) (fsSmallFiller d N K L p) (fsSmallCB d N K p j u)

theorem fsSmallSpecial_counts (d N K i : ℕ) (p : FSSmallParams) :
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallHplus d N K p)≤p.α ∧
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallHmid d N K p)≤p.β ∧
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallBminus d N K p)≤p.γ ∧
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallBmid d N K p)≤p.ζ := by
  constructor
  · unfold fsSmallHplus LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [fsSegment_length])
  constructor
  · unfold fsSmallHmid LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [fsSegment_length])
  constructor
  · unfold fsSmallBminus LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [List.length_reverse,fsSegment_length])
  · unfold fsSmallBmid LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [List.length_reverse,fsSegment_length])

theorem fsSmallCounters_spec {d N K L M j u : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N)
    (hα : p.α≤2*M) (hβ : p.β≤2*M) (hγ : p.γ≤2*M) (hζ : p.ζ≤2*M)
    (hM : 0<M) (hj : 20*M≤j) (hu : 20*M≤u)
    (hj' : j+20*M≤d*K) (hu' : u+20*M≤d*K) :
    0<fsSmallCH d N K p j u ∧
    fsSmallCH d N K p j u<LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (fsSmallFiller d N K L p) ∧
    0<fsSmallCB d N K p j u ∧
    fsSmallCB d N K p j u<LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (fsSmallFiller d N K L p) ∧
    j-6*M-1≤fsSmallCH d N K p j u ∧ fsSmallCH d N K p j u≤j ∧
    u-6*M≤fsSmallCB d N K p j u ∧ fsSmallCB d N K p j u≤u := by
  have hn : 0<d*N := Nat.mul_pos (by omega) hN
  have hi : fsSmallHW d N p<d*N := Nat.mod_lt _ hn
  have hi' : fsSmallBW d N p<d*N := Nat.mod_lt _ hn
  have H := fsSmallFiller_count p hd hN hKN hi hH hB (L:=L)
  have H' := fsSmallFiller_count p hd hN hKN hi' hH hB (L:=L)
  obtain ⟨H1,H2,H3,H4⟩ := fsSmallSpecial_counts d N K (fsSmallHW d N p) p
  obtain ⟨B1,B2,B3,B4⟩ := fsSmallSpecial_counts d N K (fsSmallBW d N p) p
  unfold fsSmallCH fsSmallCB
  split_ifs <;> omega

theorem fsSmallCuts_order {d N K L M j u : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hM : 0<M)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N)
    (hα : p.α≤2*M) (hβ : p.β≤2*M) (hγ : p.γ≤2*M) (hζ : p.ζ≤2*M)
    (hj : 20*M≤j) (hu : 20*M≤u) (hj' : j+20*M≤d*K) (hu' : u+20*M≤d*K)
    (hsep : j+20*M≤u ∨ u+20*M≤j) :
    let F := fsSmallFiller d N K L p
    let s := fsSmallHCut d N K L p j u
    let t := fsSmallBCut d N K L p j u
    0<s ∧ s<F.length ∧ 0<t ∧ t<F.length ∧
      (j<u → s<t) ∧ (u<j → t<s) ∧
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take s)=fsSmallCH d N K p j u ∧
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take t)=fsSmallCB d N K p j u := by
  obtain ⟨hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7⟩ :=
    fsSmallCounters_spec p hd hN hKN hH hB hα hβ hγ hζ hM hj hu hj' hu' (L:=L)
  let F := fsSmallFiller d N K L p
  let s := fsSmallHCut d N K L p j u
  let t := fsSmallBCut d N K L p j u
  let pa := fsSmallWindowPred d N K (fsSmallHW d N p)
  let pb := fsSmallWindowPred d N K (fsSmallBW d N p)
  have hs : s>0 ∧ s<F.length := fsSmallCut_interior pa F _ hc0 hc1
  have ht : t>0 ∧ t<F.length := fsSmallCut_interior pb F _ hc2 hc3
  have hsc : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take s)=fsSmallCH d N K p j u :=
    (fsSmallCut_spec pa F _ hc1.le).2
  have htc : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take t)=fsSmallCB d N K p j u :=
    (fsSmallCut_spec pb F _ hc3.le).2
  have hn : 0<d*N := Nat.mul_pos (by omega) hN
  have hi : fsSmallHW d N p<d*N := Nat.mod_lt _ hn
  have hi' : fsSmallBW d N p<d*N := Nat.mod_lt _ hn
  change 0<s ∧ s<F.length ∧ 0<t ∧ t<F.length ∧ (j<u → s<t) ∧ (u<j → t<s) ∧ _
  refine ⟨hs.1,hs.2,ht.1,ht.2,?_,?_,hsc,htc⟩
  · intro hju
    by_contra! h
    have H := fsListCount_take_mono pb F h
    change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take t)≤
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take s) at H
    have Hb := fsGap_smallFiller p hd hN hKN hi hi' (t:=s) (L:=L)
    unfold fsGap at Hb
    change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take s)≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take s)+4 ∧
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take s)≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take s)+4 at Hb
    omega
  · intro hju
    by_contra! h
    have H := fsListCount_take_mono pa F h
    change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take s)≤
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take t) at H
    have Hb := fsGap_smallFiller p hd hN hKN hi hi' (t:=t) (L:=L)
    unfold fsGap at Hb
    change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take t)≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take t)+4 ∧
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallBW d N p) (F.take t)≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) (fsSmallHW d N p) (F.take t)+4 at Hb
    omega

end LSZTightCycles.GeneralCycle
