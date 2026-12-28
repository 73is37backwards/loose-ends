module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAnchorEndpoints
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallRankBounds
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

theorem fsSmall_anchor_H_second {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N))
    (hi : i.val=fsSmallHA d N p) :
    (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2=j := by
  have hidx : 0<(fsSmallHmid d N K p).length := by rw [fsSmallHmid_length];have := h.layout.hb;omega
  have H := fsSmallRankCount_Hmid h.layout (incoming (d*K) i) (next i) 0 hidx
      (fsSmall_Hincoming_first h.layout i hi)
  have hw : (next i).val=fsSmallHW d N p := by change (i.val+1)%(d*N)=_;rw [hi,fsSmallHW]
  have htarget := h.hHtarget
  change rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) (next i)) (incoming (d*K) i)+1=j
  rw [H,hw,List.take_zero]
  change fsSmallHbase d N K L (fsSmallHW d N p) p+0+1=j
  omega

theorem fsSmall_anchor_B_second {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N))
    (hi : i.val=fsSmallBA d N p) :
    (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2=u := by
  have hlen := fsSmallBmid_length d N K p
  have hidx : p.ζ-1<(fsSmallBmid d N K p).length := by rw [hlen];have := h.layout.hzeta;omega
  have H := fsSmallRankCount_Bmid h (incoming (d*K) i) (next i) (p.ζ-1) hidx
    (fsSmall_Bincoming_last h.layout i hi)
  have hw : (next i).val=fsSmallBW d N p := by change (i.val+1)%(d*N)=_;rw [hi,fsSmallBW]
  have hv := incoming_mem h.layout.hk h.layout.hn i
  have hlast : (fsSmallBmid d N K p).getLast?=some (incoming (d*K) i).val := by
    have hne : fsSmallBmid d N K p≠[] := by
      intro he
      rw [he] at hlen
      have := h.layout.hzeta
      simp at hlen
      omega
    rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem]
    have he := fsSmall_Bincoming_last h.layout i hi
    have hidx' : (fsSmallBmid d N K p).length-1=p.ζ-1 := by omega
    exact congrArg some (by simpa only [hidx'] using he)
  have Hc := fsSmall_count_last_in_window (by have := h.layout.hn;omega : d*K≤d*N)
      (fsSmallBmid d N K p) (incoming (d*K) i) (next i) hv hlast
  change fsSmallCount d N K (next i).val ((fsSmallBmid d N K p).take ((fsSmallBmid d N K p).length-1))+1=
      fsSmallCount d N K (next i).val (fsSmallBmid d N K p) at Hc
  rw [hlen,hw] at Hc
  have htarget := h.hBtarget
  change rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) (next i)) (incoming (d*K) i)+1=u
  rw [H,hw]
  omega

end LSZTightCycles.GeneralCycle
