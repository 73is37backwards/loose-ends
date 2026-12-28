module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallEnd
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallEventSpacing
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

def fsSmallAllEvents (d N K L : ℕ) (p : FSSmallParams) : Finset ℕ :=
  insert (fsCutPred (fsSmallFiller d N K L p) p.s)
    (insert (fsCutPred (fsSmallFiller d N K L p) p.t) (fsSmallFixedEvents d N K L p))

theorem fsSmallUnequal_event {d N K L : ℕ} {p : FSSmallParams} (h : FSSmallLayout d N K L p)
    (i : Fin (d*N))
    (hne : (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1 ≠
      (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2) :
    i.val∈fsSmallAllEvents d N K L p := by
  have H := fsSmallUnequal_out h i hne
  unfold fsSmallEnd at H
  simp only [ite_true] at H
  have hf : ∀ v∈fsSmallFixedEvents d N K L p,v∈fsSmallAllEvents d N K L p := by
    intro v hv
    exact mem_insert_of_mem (mem_insert_of_mem hv)
  rcases H with H|H|H|H|H
  · rw [fsSmallBminus_head p (by have := h.hg; omega) (by have := h.hB; omega),Option.some.injEq] at H
    exact hf _ (mem_union_left _ (by simp [fsSmallActiveEvents,←H]))
  · rw [fsSmallHplus_last p (by have := h.ha; omega) (by have := h.hH; omega),Option.some.injEq] at H
    exact hf _ (mem_union_left _ (by simp [fsSmallActiveEvents,←H]))
  · rw [fsSmallHmid_last p (by have := h.ha; omega) (by have := h.hH; omega) (by have := h.hb; omega),Option.some.injEq] at H
    exact hf _ (mem_union_left _ (by simp [fsSmallActiveEvents,←H]))
  · rw [fsSmallBmid_head p (by have := h.hg; omega) (by have := h.hB; omega) (by have := h.hzeta; omega),Option.some.injEq] at H
    exact hf _ (mem_union_left _ (by simp [fsSmallActiveEvents,←H]))
  · obtain ⟨q,hq,hv,hq'⟩ := H
    have Hpred : fsCutPred (fsSmallFiller d N K L p) (q+1)=i.val := by
      unfold fsCutPred
      rw [show q+1-1=q by omega,hv]
      rfl
    rcases hq' with hq'|hq'|hq'
    · exact hf _ (Hpred ▸ fsSmallFillerBoundary_pred_event p h.hN (by have := h.ha; omega)
        (by have := h.hg; omega) h.hz h.hH h.hB (by omega) hq')
    · unfold fsSmallAllEvents
      rw [←hq',Hpred]
      exact mem_insert_self _ _
    · unfold fsSmallAllEvents
      rw [←hq',Hpred]
      exact mem_insert_of_mem (mem_insert_self _ _)

theorem fsSmallAllEvents_spaced {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (hR : 2*L < d*N)
    (hf : fsSpaced (d*N) L (fsSmallFixedEvents d N K L p))
    (hs : fsCutPred (fsSmallFiller d N K L p) p.s∉
      fsManyCyclicBalls (d*N) (2*L) (fsSmallFixedEvents d N K L p))
    (ht : fsCutPred (fsSmallFiller d N K L p) p.t∉
      fsManyCyclicBalls (d*N) (2*L) (fsSmallFixedEvents d N K L p))
    (hst : fsCutPred (fsSmallFiller d N K L p) p.s∉
      fsCyclicBall (d*N) (2*L) (fsCutPred (fsSmallFiller d N K L p) p.t)) :
    fsSpaced (d*N) L (fsSmallAllEvents d N K L p) := by
  let F := fsSmallFiller d N K L p
  let x := fsCutPred F p.s
  let y := fsCutPred F p.t
  have hx : x < d*N := h.order_spec.2.2 _ ((fsSmallOrder_mem p).2 (Or.inr (Or.inl (fsCutPred_mem h.hs h.hs'.le))))
  have hy : y < d*N := h.order_spec.2.2 _ ((fsSmallOrder_mem p).2 (Or.inr (Or.inl (fsCutPred_mem h.ht h.ht'.le))))
  have Ht : ∀ e∈fsSmallFixedEvents d N K L p,y∉fsCyclicBall (d*N) (2*L) e := by
    intro e he hm
    exact ht (mem_biUnion.mpr ⟨e,he,hm⟩)
  have Hs : ∀ e∈insert y (fsSmallFixedEvents d N K L p),x∉fsCyclicBall (d*N) (2*L) e := by
    intro e he hm
    rcases mem_insert.mp he with rfl|he
    · exact hst hm
    · exact hs (mem_biUnion.mpr ⟨e,he,hm⟩)
  exact fsSpaced_insert hR hx (fsSpaced_insert hR hy hf Ht) Hs

theorem fsPair_tape {n k : ℕ} (h : 0 < n) (P : ℕ→ℕ) (i : ℕ) :
    fsPair (tape n k P) i=rankPair k P ⟨i%n,Nat.mod_lt _ h⟩ := by
  unfold fsPair
  rw [tape_length,List.getElem?_eq_getElem (by rw [tape_length]; exact Nat.mod_lt _ h)]
  exact tape_get n k P ⟨i%n,Nat.mod_lt _ h⟩

theorem fsSpaced_isolated {n k L : ℕ} (hn : 0 < n) (hR : 2*L < n)
    (P : ℕ→ℕ) (E : Finset ℕ) (hE : fsSpaced n L E)
    (hbad : ∀ i : Fin n,(rankPair k P i).1 ≠ (rankPair k P i).2 → i.val∈E)
    {i : ℕ} (hi : i∈E) :
    fsIsolated (tape n k P) L i := by
  have hi' := hE.1 i hi
  intro t ht ht'
  unfold fsDiagonal
  rw [tape_length,fsPair_tape hn,fsPair_tape hn]
  constructor
  · by_contra H
    have HH := hbad ⟨(i+t)%n,Nat.mod_lt _ hn⟩ H
    have hne : (i+t)%n ≠ i := by
      by_cases h : i+t < n
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i+t),Nat.mod_eq_of_lt (by omega : i+t-n < n)]
        omega
    exact hE.2 i hi _ HH (Ne.symm hne) (fsCyclicBall_mem_forward (by omega : t ≤ 2*L))
  · by_contra H
    have HH := hbad ⟨(i+n-t)%n,Nat.mod_lt _ hn⟩ H
    have hne : (i+n-t)%n ≠ i := by
      by_cases h : t ≤ i
      · have E' : i+n-t=n+(i-t) := by omega
        rw [E',Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : i-t < n)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : i+n-t < n)]
        omega
    exact hE.2 i hi _ HH (Ne.symm hne) (fsCyclicBall_mem_backward (by omega : t ≤ 2*L))

end LSZTightCycles.GeneralCycle
