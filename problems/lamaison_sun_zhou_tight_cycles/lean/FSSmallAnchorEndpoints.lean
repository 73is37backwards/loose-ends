module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallLayout
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallTargets
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsSmallHmid_length (d N K : ℕ) (p : FSSmallParams) :
    (fsSmallHmid d N K p).length=p.β := by simp [fsSmallHmid,fsSegment_length]
theorem fsSmallBmid_length (d N K : ℕ) (p : FSSmallParams) :
    (fsSmallBmid d N K p).length=p.ζ := by simp [fsSmallBmid,fsSegment_length]

theorem fsSmall_Hincoming_first {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N)) (hi : i.val=fsSmallHA d N p) :
    (fsSmallHmid d N K p)[0]'(by rw [fsSmallHmid_length];have := h.hb;omega)=(incoming (d*K) i).val := by
  have ha := h.ha
  have hH := h.hH
  have hβ := h.hb
  change ((List.range p.β).map (fsChain d N K 0 (fsSmallHphase N K p+p.α*K)))[0]'(by simp;omega)=_
  simp only [List.getElem_map,List.getElem_range]
  rw [fsSmallHphase,fsChain_shift,fsChain_shift,show N+1-p.α+(p.α+0)=1+N by omega,fsChain_period]
  rw [fsChain_succ (t:=0) h.hN (by have := h.hd;omega : 0<d)]
  change (fsChain d N K 0 p.a 0+d*K)%(d*N)=(i.val+d*K)%(d*N)
  rw [hi]
  simp [fsSmallHA,fsChain]

theorem fsSmall_Bincoming_last {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N)) (hi : i.val=fsSmallBA d N p) :
    (fsSmallBmid d N K p)[p.ζ-1]'(by rw [fsSmallBmid_length];have := h.hzeta;omega)=(incoming (d*K) i).val := by
  have hg := h.hg
  have hB := h.hB
  have hzeta := h.hzeta
  change (fsSegment d N K 1 (fsSmallBphase N K p+p.γ*K) p.ζ).reverse[p.ζ-1]'(by rw [List.length_reverse,fsSegment_length];omega)=_
  rw [List.getElem_reverse]
  simp only [fsSegment_length,show p.ζ-1-(p.ζ-1)=0 by omega]
  change ((List.range p.ζ).map (fsChain d N K 1 (fsSmallBphase N K p+p.γ*K)))[0]'(by simp;omega)=_
  simp only [List.getElem_map,List.getElem_range]
  rw [fsSmallBphase,fsChain_shift,fsChain_shift,show N+1-p.γ+(p.γ+0)=1+N by omega,fsChain_period]
  rw [fsChain_succ (t:=0) h.hN (by have := h.hd;omega : 1<d)]
  change (fsChain d N K 1 p.b 0+d*K)%(d*N)=(i.val+d*K)%(d*N)
  rw [hi]
  simp [fsSmallBA,fsChain]

theorem fsSmall_count_last_in_window {n k : ℕ} (hn : k≤n)
    (A : List ℕ) (v i : Fin n) (hv : v∈edge k i) (hlast : A.getLast?=some v.val) :
    LSZTightCycles.ShortCycle.fsListCount n k i.val (A.take (A.length-1))+1=LSZTightCycles.ShortCycle.fsListCount n k i.val A := by
  have hne : A≠[] := by intro H; simp [H] at hlast
  have hpos : 0<A.length := by
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons h t => simp
  have hsplit : A.take (A.length-1)++[v.val]=A := by
    have H := List.take_succ_eq_append_getElem (l:=A) (i:=A.length-1) (by omega)
    rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem] at hlast
    simp only [Option.some.injEq] at hlast
    rw [hlast,show A.length-1+1=A.length by omega,List.take_length] at H
    exact H.symm
  have hwin := (fs_window_edge hn i v).mpr hv
  conv_rhs => rw [←hsplit]
  rw [LSZTightCycles.ShortCycle.fsListCount_append]
  simp [LSZTightCycles.ShortCycle.fsListCount,hwin]

end LSZTightCycles.GeneralCycle
