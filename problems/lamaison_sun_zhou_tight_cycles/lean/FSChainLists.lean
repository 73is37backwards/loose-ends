module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainBalance
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSRankList
@[expose] public section
namespace LSZTightCycles.ShortCycle

open Finset

def fsSegment (d N K c a m : ℕ) : List ℕ :=
  (List.range m).map (fsChain d N K c a)

theorem fsSegment_length (d N K c a m : ℕ) :
    (fsSegment d N K c a m).length=m := by simp [fsSegment]

theorem fsSegment_nodup {d N K c a m : ℕ} (hK : Nat.Coprime K N) (hc : c<d)
    (hm : m≤N) : (fsSegment d N K c a m).Nodup := by
  apply (List.nodup_map_iff_inj_on (List.nodup_range (n:=m))).2
  intro s hs t ht he
  exact fsChain_injective hK hc (lt_of_lt_of_le (List.mem_range.mp hs) hm)
    (lt_of_lt_of_le (List.mem_range.mp ht) hm) he

theorem fsSegment_vertex_bound {d N K c a m v : ℕ} (hN : 0<N) (hc : c<d)
    (hv : v∈fsSegment d N K c a m) : v<d*N := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
  exact fsChain_lt hN hc

theorem fsSegment_vertex_residue {d N K c a m v : ℕ} (hc : c<d)
    (hv : v∈fsSegment d N K c a m) : v%d=c := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
  exact fsChain_mod hc

theorem fsSegment_full_mem {d N K c a v : ℕ} (hN : 0<N) (hK : Nat.Coprime K N)
    (hc : c<d) (hv : v<d*N) (hres : v%d=c) :
    v∈fsSegment d N K c a N := by
  have hd : 0<d := by omega
  have hq : v/d<N := (Nat.div_lt_iff_lt_mul hd).2 (by simpa [mul_comm] using hv)
  let f : Fin N→Fin N := fun t => ⟨(a+t.val*K)%N,Nat.mod_lt _ hN⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Fin.ext
    apply fsChain_injective (d:=1) (c:=0) (a:=a) hK (by decide)
      x.isLt y.isLt
    have H := congrArg Fin.val he
    simpa [fsChain,fsPhys,f] using H
  obtain ⟨t,ht⟩ := Finite.injective_iff_surjective.mp hf ⟨v/d,hq⟩
  apply List.mem_map.mpr
  refine ⟨t.val,List.mem_range.mpr t.isLt,?_⟩
  have H := congrArg Fin.val ht
  change (a+t.val*K)%N=v/d at H
  unfold fsChain fsPhys
  rw [H,←hres,Nat.div_add_mod]

theorem fsListCount_segment (d N K c a m i : ℕ) :
    fsListCount (d*N) (d*K) i (fsSegment d N K c a m)=fsSegmentCount d N K c a m i := by
  unfold fsListCount fsSegment fsSegmentCount
  rw [List.filter_map,List.length_map]
  let L := (List.range m).filter (fun t => decide (fsInWindow (d*N) (d*K) i (fsChain d N K c a t)))
  have he : L.toFinset=(range m).filter
      (fun t => fsInWindow (d*N) (d*K) i (fsChain d N K c a t)) := by
    ext t
    simp [L]
  have hnd : L.Nodup := (List.nodup_range (n:=m)).filter _
  rw [←he,List.toFinset_card_of_nodup hnd]
  rfl

theorem fsSegment_append (d N K c a m b : ℕ) :
    fsSegment d N K c a (m+b)=fsSegment d N K c a m++fsSegment d N K c (a+m*K) b := by
  unfold fsSegment
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,fsChain]
  congr 1
  ring

end LSZTightCycles.ShortCycle
