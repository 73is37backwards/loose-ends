module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallEvents
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAdjacent
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSInsertPrefix
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

/-- Conditions for an ordered chain-piece layout; all supplied later by the
explicit length/phase and target selectors. -/
structure FSSmallLayout (d N K L : ℕ) (p : FSSmallParams) : Prop where
  hd : 2  ≤  d
  hN : 0  <  N
  hKN : K  <  N
  hK : Nat.Coprime K N
  hn : d*K+2  ≤  d*N
  hk : 3  ≤  d*K
  ha : 2  ≤  p.α
  hb : 2  ≤  p.β
  hg : 2  ≤  p.γ
  hzeta : 2  ≤  p.ζ
  hz : 0  <  p.z
  hH : p.α+p.β+p.z  <  N
  hB : p.γ+p.ζ  <  N
  hs : 0  <  p.s
  ht : 0  <  p.t
  hs' : p.s  <  (fsSmallFiller d N K L p).length
  ht' : p.t  <  (fsSmallFiller d N K L p).length

theorem FSSmallLayout.order_spec {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) :
    (fsSmallOrder d N K L p).Nodup ∧ (fsSmallOrder d N K L p).length=d*N ∧
      (∀ v∈fsSmallOrder d N K L p,v < d*N) :=
  fsSmallOrder_spec p h.hd h.hN h.hK h.hH.le h.hB.le

theorem FSSmallLayout.rank_order {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) :
    RankOrder (d*N) (fsRank (fsSmallOrder d N K L p)) :=
  fsSmallOrder_rank p h.hd h.hN h.hK h.hH.le h.hB.le

theorem FSSmallLayout.filler_nodup {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) : (fsSmallFiller d N K L p).Nodup := by
  have H := h.order_spec.1
  unfold fsSmallOrder at H
  have H' := ((List.nodup_append.mp (List.nodup_append.mp H).1).2.1)
  have H'' := (fsInsertTwo_perm (fsSmallFiller d N K L p) (fsSmallHmid d N K p)
    (fsSmallBmid d N K p) p.s p.t).nodup_iff.mp H'
  exact (List.nodup_append.mp (List.nodup_append.mp H'').1).1

theorem fsSmallOrder_mem {d N K L : ℕ} (p : FSSmallParams) {v : ℕ} :
    v∈fsSmallOrder d N K L p ↔
      v∈fsSmallBminus d N K p ∨ v∈fsSmallFiller d N K L p ∨
      v∈fsSmallHmid d N K p ∨ v∈fsSmallBmid d N K p ∨ v∈fsSmallHplus d N K p := by
  unfold fsSmallOrder
  rw [List.mem_append,List.mem_append,(fsInsertTwo_perm _ _ _ _ _).mem_iff]
  simp only [List.mem_append]
  tauto

theorem fsSmallOrder_adj_bminus {d N K L : ℕ} (p : FSSmallParams) {x y : ℕ}
    (h : fsAdjacent (fsSmallBminus d N K p) x y) :
    fsAdjacent (fsSmallOrder d N K L p) x y := by
  unfold fsSmallOrder
  exact (h.append_right _).append_right _

theorem fsSmallOrder_adj_hplus {d N K L : ℕ} (p : FSSmallParams) {x y : ℕ}
    (h : fsAdjacent (fsSmallHplus d N K p) x y) :
    fsAdjacent (fsSmallOrder d N K L p) x y := by
  unfold fsSmallOrder
  exact h.append_left _

theorem fsSmallOrder_adj_hmid {d N K L : ℕ} (p : FSSmallParams) {x y : ℕ}
    (h : fsAdjacent (fsSmallHmid d N K p) x y) :
    fsAdjacent (fsSmallOrder d N K L p) x y := by
  unfold fsSmallOrder fsInsertTwo
  split_ifs
  · exact ((((h.append_left _).append_right _).append_right _).append_right _).append_left _ |>.append_right _
  · exact ((h.append_left _).append_right _).append_left _ |>.append_right _

theorem fsSmallOrder_adj_bmid {d N K L : ℕ} (p : FSSmallParams) {x y : ℕ}
    (h : fsAdjacent (fsSmallBmid d N K p) x y) :
    fsAdjacent (fsSmallOrder d N K L p) x y := by
  unfold fsSmallOrder fsInsertTwo
  split_ifs
  · exact ((h.append_left _).append_right _).append_left _ |>.append_right _
  · exact ((((h.append_left _).append_right _).append_right _).append_right _).append_left _ |>.append_right _

theorem fsSmallOrder_adj_filler {d N K L : ℕ} (p : FSSmallParams)
    (q : ℕ) (hq : q+1 < (fsSmallFiller d N K L p).length)
    (hs : q+1 ≠ p.s) (ht : q+1 ≠ p.t) :
    fsAdjacent (fsSmallOrder d N K L p) ((fsSmallFiller d N K L p)[q]'(by omega))
      (fsSmallFiller d N K L p)[q+1] := by
  unfold fsSmallOrder
  exact ((fsAdjacent_insertTwo _ _ _ q p.s p.t hq hs ht).append_left _).append_right _

theorem fsSmallAdjacent_diagonal {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N))
    (ha : fsAdjacent (fsSmallOrder d N K L p) i.val (incoming (d*K) i).val ∨
      fsAdjacent (fsSmallOrder d N K L p) (incoming (d*K) i).val i.val) :
    (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1=
      (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2 := by
  apply rankPair_adjacent_numeric h.hk h.hn h.rank_order
  rcases ha with ha|ha
  · exact Or.inl (fsAdjacent_rank h.order_spec.1 ha)
  · exact Or.inr (fsAdjacent_rank h.order_spec.1 ha)

end LSZTightCycles.GeneralCycle
