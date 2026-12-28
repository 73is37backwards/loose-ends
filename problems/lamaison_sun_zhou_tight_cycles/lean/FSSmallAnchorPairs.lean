module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallSpecialRanks
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallOuterRanks
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsSmall_anchor_H_pair {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N))
    (hi : i.val=fsSmallHA d N p) :
    rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i=(d*K,j) := by
  apply Prod.ext
  · have hlast : (fsSmallHplus d N K p).getLast?=some i.val := by
      rw [hi]
      exact fsSmallHplus_last p (by have := h.layout.ha;omega) (by have := h.layout.hH;omega)
    exact fsSmallHplus_last_rank h.layout i i (current_mem h.layout.hk h.layout.hn i) hlast
  · exact fsSmall_anchor_H_second h i hi

theorem fsSmall_anchor_B_pair {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N))
    (hi : i.val=fsSmallBA d N p) :
    rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i=(1,u) := by
  apply Prod.ext
  · have hhead : (fsSmallBminus d N K p).head?=some i.val := by
      rw [hi]
      exact fsSmallBminus_head p (by have := h.layout.hg;omega) (by have := h.layout.hB;omega)
    exact fsSmallBminus_head_rank h.layout i i hhead
  · exact fsSmall_anchor_B_second h i hi

end LSZTightCycles.GeneralCycle
