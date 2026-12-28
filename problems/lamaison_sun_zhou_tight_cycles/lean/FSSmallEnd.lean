module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallLayout
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsSegment_head_val {d N K c a m : ℕ} (hm : 0  <  m) :
    (fsSegment d N K c a m).head?=some (fsChain d N K c a 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp [fsSegment,List.range_succ_eq_map]

theorem fsSegment_forward_or_last {d N K c a m v : ℕ}
    (hN : 0  <  N) (hc : c  <  d) (hv : v∈fsSegment d N K c a m) :
    fsAdjacent (fsSegment d N K c a m) v ((v+d*K)%(d*N)) ∨
      (fsSegment d N K c a m).getLast?=some v := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at ht
  by_cases h : t+1  <  m
  · left
    rw [←fsChain_succ hN hc]
    exact fsAdjacent_segment h
  · right
    rw [fsSegment_last_val (by omega)]
    have E : m-1=t := by omega
    rw [E]

theorem fsSegment_backward_or_head {d N K c a m v : ℕ}
    (hN : 0  <  N) (hc : c  <  d) (hv : v∈fsSegment d N K c a m) :
    (∃ w  <  d*N, (w+d*K)%(d*N)=v ∧ fsAdjacent (fsSegment d N K c a m) w v) ∨
      (fsSegment d N K c a m).head?=some v := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at ht
  by_cases h : t=0
  · right
    subst t
    exact fsSegment_head_val (by omega)
  · left
    refine ⟨fsChain d N K c a (t-1),fsChain_lt hN hc,?_,?_⟩
    · rw [←fsChain_succ hN hc,show t-1+1=t by omega]
    · have H := fsAdjacent_segment (d:=d) (N:=N) (K:=K) (c:=c) (a:=a) (i:=t-1) (m:=m) (by omega)
      rwa [show t-1+1=t by omega] at H

theorem fsAddMod_inj {n k x y : ℕ} (hk : k < n) (hx : x < n) (hy : y < n)
    (h : (x+k)%n=(y+k)%n) : x=y := by
  by_cases h1 : x+k < n
  · rw [Nat.mod_eq_of_lt h1] at h
    by_cases h2 : y+k < n
    · rw [Nat.mod_eq_of_lt h2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ y+k),Nat.mod_eq_of_lt (by omega : y+k-n < n)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x+k),Nat.mod_eq_of_lt (by omega : x+k-n < n)] at h
    by_cases h2 : y+k < n
    · rw [Nat.mod_eq_of_lt h2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ y+k),Nat.mod_eq_of_lt (by omega : y+k-n < n)] at h
      omega

def fsSmallEnd (d N K L : ℕ) (p : FSSmallParams) (v : ℕ) (out : Bool) : Prop :=
  (if out then (fsSmallBminus d N K p).head?=some v else (fsSmallBminus d N K p).getLast?=some v) ∨
  (if out then (fsSmallHplus d N K p).getLast?=some v else (fsSmallHplus d N K p).head?=some v) ∨
  (if out then (fsSmallHmid d N K p).getLast?=some v else (fsSmallHmid d N K p).head?=some v) ∨
  (if out then (fsSmallBmid d N K p).head?=some v else (fsSmallBmid d N K p).getLast?=some v) ∨
  (∃ q  <  (fsSmallFiller d N K L p).length,
    (fsSmallFiller d N K L p)[q]?=some v ∧
    (let t:=if out then q+1 else q
     fsBlockBoundary (fsSmallFillerPieces d N K L p) t ∨ t=p.s ∨ t=p.t))

theorem fsSmallUnequal_out {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N))
    (hne : (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1 ≠
      (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2) :
    fsSmallEnd d N K L p i.val true := by
  have hm := fsList_cover h.order_spec.1 h.order_spec.2.1 h.order_spec.2.2 i
  have hi := i.isLt
  have H := (fsSmallOrder_mem p).mp hm
  rcases H with H|H|H|H|H
  · have H' : i.val∈fsSegment d N K 1 (fsSmallBphase N K p) p.γ := by
      simpa [fsSmallBminus] using H
    rcases fsSegment_forward_or_last h.hN (by have := h.hd; omega : 1 < d) H' with ha|he
    · apply False.elim
      apply hne
      apply fsSmallAdjacent_diagonal h i
      right
      exact fsSmallOrder_adj_bminus p ha.reverse
    · exact Or.inl (by simpa [fsSmallBminus,List.head?_reverse] using he)
  · let F := fsSmallFiller d N K L p
    have H' : i.val∈F := H
    let q := F.idxOf i.val
    have hq : q < F.length := List.idxOf_lt_length_of_mem H'
    have hval : F[q]=i.val := List.getElem_idxOf hq
    by_cases hh : fsBlockBoundary (fsSmallFillerPieces d N K L p) (q+1) ∨ q+1=p.s ∨ q+1=p.t
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q,hq,?_,hh⟩)))
      rw [List.getElem?_eq_getElem hq,hval]
    · have hq' : q+1 < F.length := by
        by_contra! hbad
        have E : q+1=F.length := by omega
        apply hh
        left
        rw [E]
        change fsBlockBoundary (fsSmallFillerPieces d N K L p) (fsSmallFiller d N K L p).length
        rw [←fsSmallFillerPieces_flatten]
        exact fsBlockBoundary_length _
      have hno : ¬fsBlockBoundary (fsSmallFillerPieces d N K L p) (q+1) := fun H=>hh (Or.inl H)
      have HS := fsSmallFiller_successor p h.hd h.hN q hq' hno
      have HA := fsSmallOrder_adj_filler p q hq' (fun H=>hh (Or.inr (Or.inl H))) (fun H=>hh (Or.inr (Or.inr H)))
      change (F[q]+d*K)%(d*N)=F[q+1] at HS
      change fsAdjacent (fsSmallOrder d N K L p) F[q] F[q+1] at HA
      rw [hval] at HA HS
      rw [←HS] at HA
      exact (hne (fsSmallAdjacent_diagonal h i (Or.inl HA))).elim
  · have H' : i.val∈fsSegment d N K 0 (fsSmallHphase N K p+p.α*K) p.β := H
    rcases fsSegment_forward_or_last h.hN (by have := h.hd; omega : 0 < d) H' with ha|he
    · exact (hne (fsSmallAdjacent_diagonal h i (Or.inl (fsSmallOrder_adj_hmid p ha)))).elim
    · exact Or.inr (Or.inr (Or.inl he))
  · have H' : i.val∈fsSegment d N K 1 (fsSmallBphase N K p+p.γ*K) p.ζ := by
      simpa [fsSmallBmid] using H
    rcases fsSegment_forward_or_last h.hN (by have := h.hd; omega : 1 < d) H' with ha|he
    · exact (hne (fsSmallAdjacent_diagonal h i (Or.inr (fsSmallOrder_adj_bmid p ha.reverse)))).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [fsSmallBmid,List.head?_reverse] using he))))
  · have H' : i.val∈fsSegment d N K 0 (fsSmallHphase N K p) p.α := H
    rcases fsSegment_forward_or_last h.hN (by have := h.hd; omega : 0 < d) H' with ha|he
    · exact (hne (fsSmallAdjacent_diagonal h i (Or.inl (fsSmallOrder_adj_hplus p ha)))).elim
    · exact Or.inr (Or.inl he)

theorem fsSmallUnequal_in {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N))
    (hne : (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).1 ≠
      (rankPair (d*K) (fsRank (fsSmallOrder d N K L p)) i).2) :
    fsSmallEnd d N K L p (incoming (d*K) i).val false := by
  let v := incoming (d*K) i
  have hm := fsList_cover h.order_spec.1 h.order_spec.2.1 h.order_spec.2.2 v
  have H := (fsSmallOrder_mem p).mp hm
  have hklt : d*K < d*N := by have := h.hn; omega
  have ho : ∀ w < d*N,(w+d*K)%(d*N)=v.val → w=i.val :=
    fun w hw he=>fsAddMod_inj hklt hw i.isLt he
  change fsSmallEnd d N K L p v.val false
  rcases H with H|H|H|H|H
  · have H' : v.val∈fsSegment d N K 1 (fsSmallBphase N K p) p.γ := by
      simpa [fsSmallBminus] using H
    rcases fsSegment_backward_or_head h.hN (by have := h.hd; omega : 1 < d) H' with ⟨w,hw,he,ha⟩|he
    · rw [ho w hw he] at ha
      exact (hne (fsSmallAdjacent_diagonal h i (Or.inr (fsSmallOrder_adj_bminus p ha.reverse)))).elim
    · exact Or.inl (by simpa [fsSmallBminus,←List.head?_reverse] using he)
  · let F := fsSmallFiller d N K L p
    have H' : v.val∈F := H
    let q := F.idxOf v.val
    have hq : q < F.length := List.idxOf_lt_length_of_mem H'
    have hval : F[q]=v.val := List.getElem_idxOf hq
    by_cases hh : fsBlockBoundary (fsSmallFillerPieces d N K L p) q ∨ q=p.s ∨ q=p.t
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q,hq,?_,hh⟩)))
      rw [List.getElem?_eq_getElem hq,hval]
    · have hq0 : 0 < q := by
        by_contra! hbad
        have E : q=0 := by omega
        exact hh (Or.inl (E ▸ fsBlockBoundary_zero _))
      have E : q-1+1=q := by omega
      have Hs := fsSmallFiller_successor (K:=K) (L:=L) p h.hd h.hN (q-1) (by change q-1+1<F.length; omega)
        (by rw [E]; exact fun H=>hh (Or.inl H))
      have HA := fsSmallOrder_adj_filler (d:=d) (N:=N) (K:=K) (L:=L) p (q-1) (by change q-1+1<F.length; omega)
        (by rw [E]; exact fun H=>hh (Or.inr (Or.inl H)))
        (by rw [E]; exact fun H=>hh (Or.inr (Or.inr H)))
      change (F[q-1]+d*K)%(d*N)=F[q-1+1] at Hs
      change fsAdjacent (fsSmallOrder d N K L p) F[q-1] F[q-1+1] at HA
      simp only [E,hval] at Hs HA
      have hw : F[q-1] < d*N := h.order_spec.2.2 _ ((fsSmallOrder_mem p).2 (Or.inr (Or.inl (List.getElem_mem _))))
      have Hw := ho _ hw Hs
      rw [Hw] at HA
      exact (hne (fsSmallAdjacent_diagonal h i (Or.inl HA))).elim
  · have H' : v.val∈fsSegment d N K 0 (fsSmallHphase N K p+p.α*K) p.β := H
    rcases fsSegment_backward_or_head h.hN (by have := h.hd; omega : 0 < d) H' with ⟨w,hw,he,ha⟩|he
    · rw [ho w hw he] at ha
      exact (hne (fsSmallAdjacent_diagonal h i (Or.inl (fsSmallOrder_adj_hmid p ha)))).elim
    · exact Or.inr (Or.inr (Or.inl he))
  · have H' : v.val∈fsSegment d N K 1 (fsSmallBphase N K p+p.γ*K) p.ζ := by simpa [fsSmallBmid] using H
    rcases fsSegment_backward_or_head h.hN (by have := h.hd; omega : 1 < d) H' with ⟨w,hw,he,ha⟩|he
    · rw [ho w hw he] at ha
      exact (hne (fsSmallAdjacent_diagonal h i (Or.inr (fsSmallOrder_adj_bmid p ha.reverse)))).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [fsSmallBmid,←List.head?_reverse] using he))))
  · have H' : v.val∈fsSegment d N K 0 (fsSmallHphase N K p) p.α := H
    rcases fsSegment_backward_or_head h.hN (by have := h.hd; omega : 0 < d) H' with ⟨w,hw,he,ha⟩|he
    · rw [ho w hw he] at ha
      exact (hne (fsSmallAdjacent_diagonal h i (Or.inl (fsSmallOrder_adj_hplus p ha)))).elim
    · exact Or.inr (Or.inl he)

end LSZTightCycles.GeneralCycle
