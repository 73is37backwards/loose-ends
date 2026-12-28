module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallSafe
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallIsolate
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAnchorPairs
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsSmallFillerEnd_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N))
    (hvi : v∈edge (d*K) i) (q : ℕ) (hq : q < (fsSmallFiller d N K L p).length)
    (hv : (fsSmallFiller d N K L p)[q]?=some v.val)
    (he : fsBlockBoundary (fsSmallFillerPieces d N K L p) q ∨
      fsBlockBoundary (fsSmallFillerPieces d N K L p) (q+1) ∨
      q=p.s ∨ q+1=p.s ∨ q=p.t ∨ q+1=p.t) :
    fsSmallLocalRank d N K L p v i∉S := by
  rw [List.getElem?_eq_getElem hq,Option.some.injEq] at hv
  rcases he with he|he|he|he|he|he
  · exact fsSmallFiller_original_safe h v i q hq hv hvi (Or.inl he)
  · exact fsSmallFiller_original_safe h v i q hq hv hvi (Or.inr he)
  · exact fsSmallFiller_cutH_safe h v i q hq hv (Or.inl he)
  · exact fsSmallFiller_cutH_safe h v i q hq hv (Or.inr he)
  · exact fsSmallFiller_cutB_safe h v i q hq hv (Or.inl he)
  · exact fsSmallFiller_cutB_safe h v i q hq hv (Or.inr he)

theorem fsSmall_out_rank_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N))
    (hHA : i.val ≠ fsSmallHA d N p) (hBA : i.val ≠ fsSmallBA d N p)
    (hne : (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1 ≠
      (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2) :
    (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1∉S := by
  have H := fsSmallUnequal_out h.layout i hne
  unfold fsSmallEnd at H
  simp only [ite_true] at H
  change fsSmallLocalRank d N K L p i i∉S
  rcases H with H|H|H|H|H
  · rw [fsSmallBminus_head p (by have := h.layout.hg; omega) (by have := h.layout.hB; omega),Option.some.injEq] at H
    exact (hBA H.symm).elim
  · rw [fsSmallHplus_last p (by have := h.layout.ha; omega) (by have := h.layout.hH; omega),Option.some.injEq] at H
    exact (hHA H.symm).elim
  · exact fsSmallHmid_last_safe h i i H (current_mem h.layout.hk h.layout.hn i)
  · exact fsSmallBmid_head_safe h i i H
  · obtain ⟨q,hq,hv,he⟩ := H
    apply fsSmallFillerEnd_safe h i i (current_mem h.layout.hk h.layout.hn i) q hq hv
    tauto

theorem fsSmall_in_rank_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (i : Fin (d*N))
    (hne : (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1 ≠
      (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2) :
    (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2∉S := by
  have H := fsSmallUnequal_in h.layout i hne
  unfold fsSmallEnd at H
  let v := incoming (d*K) i
  let i' := next i
  have hv : v∈edge (d*K) i' := incoming_mem h.layout.hk h.layout.hn i
  change fsSmallLocalRank d N K L p v i'∉S
  rcases H with H|H|H|H|H
  · exact fsSmallBminus_last_safe h i' v hv H
  · exact fsSmallHplus_head_safe h i' v H
  · exact fsSmallHmid_head_safe h v i' H
  · exact fsSmallBmid_last_safe h v i' H hv
  · obtain ⟨q,hq,hv',he⟩ := H
    apply fsSmallFillerEnd_safe h v i' hv q hq hv'
    tauto

/-- All rank and spacing hypotheses are supplied by the explicit small-divisor
selection and exact target-cut certificate. -/
theorem fsSmallGood_ofCert {d N K L j u : ℕ} {p : FSSmallParams} {S G tiny : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (hR : 2*L < d*N)
    (hspace : fsSpaced (d*N) L (fsSmallAllEvents d N K L p)) :
    fsGoodTape (d*K) L S G tiny j u
      (tape (d*N) (d*K) (fsRank (fsSmallOrder d N K L p))) := by
  let P := fsRank (fsSmallOrder d N K L p)
  let W := tape (d*N) (d*K) P
  have hn : 0 < d*N := by omega
  have ha : fsSmallHA d N p∈fsSmallAllEvents d N K L p := by
    unfold fsSmallAllEvents
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    apply mem_union_left
    simp [fsSmallActiveEvents,fsSmallHA,fsSmallHA']
  have hb : fsSmallBA d N p∈fsSmallAllEvents d N K L p := by
    unfold fsSmallAllEvents
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    apply mem_union_left
    simp [fsSmallActiveEvents,fsSmallBA,fsSmallBA']
  have hbad : ∀ i:Fin (d*N),(rankPair (d*K) P i).1 ≠ (rankPair (d*K) P i).2 →
      i.val∈fsSmallAllEvents d N K L p := fun i hi=>fsSmallUnequal_event h.layout i hi
  have hIso {i : ℕ} (hi : i∈fsSmallAllEvents d N K L p) :
      fsIsolated W L i := fsSpaced_isolated hn hR P _ hspace hbad hi
  have hlen : W.length=d*N := tape_length _ _ _
  have hpair (i : ℕ) (hi : i < d*N) :
      fsPair W i=rankPair (d*K) P ⟨i,hi⟩ := by
    unfold W
    rw [fsPair_tape hn P i]
    have H : (⟨i%(d*N),Nat.mod_lt i hn⟩ : Fin (d*N))=⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [H]
  have hHa : fsSmallHA d N p < d*N := hspace.1 _ ha
  have hBa : fsSmallBA d N p < d*N := hspace.1 _ hb
  unfold fsGoodTape
  change (∃ i < W.length,fsPair W i=(d*K,j) ∧ fsIsolated W L i) ∧ _
  refine ⟨⟨fsSmallHA d N p,by rw [hlen]; exact hHa,?_,hIso ha⟩,?_⟩
  · rw [hpair _ hHa]
    exact fsSmall_anchor_H_pair h _ rfl
  · intro i hi
    have hi' : i < d*N := by rwa [hlen] at hi
    let I : Fin (d*N) := ⟨i,hi'⟩
    dsimp only
    rw [hpair i hi']
    intro hne
    by_cases hA : i=fsSmallHA d N p
    · exact Or.inr ⟨hIso (by rw [hA]; exact ha),Or.inl (fsSmall_anchor_H_pair h I hA)⟩
    by_cases hB : i=fsSmallBA d N p
    · exact Or.inr ⟨hIso (by rw [hB]; exact hb),Or.inr (Or.inl (fsSmall_anchor_B_pair h I hB))⟩
    exact Or.inl ⟨fsSmall_out_rank_safe h I hA hB hne,fsSmall_in_rank_safe h I hne⟩

end LSZTightCycles.GeneralCycle
