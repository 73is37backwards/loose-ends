module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallRankBounds
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSInsertRankPrefix
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsSmallOrder_count {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N)) :
    fsSmallCount d N K i.val (fsSmallOrder d N K L p)=d*K := by
  have H := fsSmallOrder_perm d N K L p h.hH.le h.hB.le
  unfold fsSmallCount
  change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i.val (fsSmallOrder d N K L p)=d*K
  unfold LSZTightCycles.ShortCycle.fsListCount
  rw [(H.filter _).length_eq]
  exact fsSmallFull_count p h.hd h.hN h.hKN i.isLt

theorem fsSmallCount_singleton {d N K : ℕ} (hkn : d*K≤d*N)
    (i v : Fin (d*N)) (hv : v∈edge (d*K) i) :
    fsSmallCount d N K i.val [v.val]=1 := by
  have H := (fs_window_edge hkn i v).2 hv
  simp [fsSmallCount,LSZTightCycles.ShortCycle.fsListCount,H]

theorem fsSmallBminus_head_rank {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i v : Fin (d*N))
    (hv : (fsSmallBminus d N K p).head?=some v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1=1 := by
  obtain ⟨B,he⟩ := List.head?_eq_some_iff.mp hv
  have hsplit : fsSmallOrder d N K L p=[]++v.val::
      (B++fsInsertTwo (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) p.s p.t++
        fsSmallHplus d N K p) := by
    unfold fsSmallOrder
    rw [he]
    simp
  rw [fsRank_count_of_split (by have := h.hn; omega) v i hsplit h.order_spec.1 h.order_spec.2.2]
  rfl

theorem fsSmallBminus_last_rank {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i v : Fin (d*N))
    (hv : v∈edge (d*K) i) (hlast : (fsSmallBminus d N K p).getLast?=some v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1=
      fsSmallCount d N K i.val (fsSmallBminus d N K p) := by
  obtain ⟨A,he⟩ := List.getLast?_eq_some_iff.mp hlast
  have hsplit : fsSmallOrder d N K L p=A++v.val::
      (fsInsertTwo (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) p.s p.t++
        fsSmallHplus d N K p) := by
    unfold fsSmallOrder
    rw [he]
    simp [List.append_assoc]
  rw [fsRank_count_of_split (by have := h.hn; omega) v i hsplit h.order_spec.1 h.order_spec.2.2,he]
  unfold fsSmallCount
  rw [LSZTightCycles.ShortCycle.fsListCount_append]
  exact congrArg (LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i.val A + ·)
    (fsSmallCount_singleton (by have := h.hn; omega) i v hv).symm

theorem fsSmallHplus_head_rank {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i v : Fin (d*N))
    (hhead : (fsSmallHplus d N K p).head?=some v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1=
      d*K-fsSmallCount d N K i.val (fsSmallHplus d N K p)+1 := by
  obtain ⟨B,he⟩ := List.head?_eq_some_iff.mp hhead
  let A := fsSmallBminus d N K p++
    fsInsertTwo (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) p.s p.t
  have hsplit : fsSmallOrder d N K L p=A++v.val::B := by
    unfold fsSmallOrder
    rw [he]
  have Hcount := fsSmallOrder_count h i
  change fsSmallCount d N K i.val (A++fsSmallHplus d N K p)=d*K at Hcount
  unfold fsSmallCount at Hcount
  rw [LSZTightCycles.ShortCycle.fsListCount_append] at Hcount
  rw [fsRank_count_of_split (by have := h.hn; omega) v i hsplit h.order_spec.1 h.order_spec.2.2]
  unfold fsSmallCount
  omega

theorem fsSmallHplus_last_rank {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i v : Fin (d*N))
    (hv : v∈edge (d*K) i) (hlast : (fsSmallHplus d N K p).getLast?=some v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1=d*K := by
  obtain ⟨B,he⟩ := List.getLast?_eq_some_iff.mp hlast
  let A := fsSmallBminus d N K p++
    fsInsertTwo (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) p.s p.t++B
  have hsplit : fsSmallOrder d N K L p=A++v.val::[] := by
    unfold fsSmallOrder
    rw [he]
    simp [A,List.append_assoc]
  have Hcount := fsSmallOrder_count h i
  rw [hsplit] at Hcount
  unfold fsSmallCount at Hcount
  rw [LSZTightCycles.ShortCycle.fsListCount_append] at Hcount
  have H1 := fsSmallCount_singleton (by have := h.hn; omega) i v hv
  rw [fsRank_count_of_split (by have := h.hn; omega) v i hsplit h.order_spec.1 h.order_spec.2.2]
  change LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i.val [v.val]=1 at H1
  omega

theorem fsSmallBminus_last_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i v : Fin (d*N))
    (hv : v∈edge (d*K) i) (hlast : (fsSmallBminus d N K p).getLast?=some v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1∉S := by
  rw [fsSmallBminus_last_rank h.layout i v hv hlast]
  obtain ⟨_,_,_,_,hl,hu,_,_⟩ := fsSmallCount_bounds h.layout i
  exact fsRankBall_avoid h.hγsafe (by omega) (by omega)

theorem fsSmallHplus_head_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i v : Fin (d*N))
    (hhead : (fsSmallHplus d N K p).head?=some v.val) :
    rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1∉S := by
  rw [fsSmallHplus_head_rank h.layout i v hhead]
  obtain ⟨hl,hu,_,_,_,_,_,_⟩ := fsSmallCount_bounds h.layout i
  exact fsRankBall_avoid h.hαsafe (by omega) (by omega)

end LSZTightCycles.GeneralCycle
