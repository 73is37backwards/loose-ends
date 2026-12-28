module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallPieces
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle

/-- Two-window discrepancy in a list of physical vertices. -/
def fsGap (n k i j : ℕ) (A : List ℕ) (R : ℕ) : Prop :=
  LSZTightCycles.ShortCycle.fsListCount n k i A≤LSZTightCycles.ShortCycle.fsListCount n k j A+R ∧
  LSZTightCycles.ShortCycle.fsListCount n k j A≤LSZTightCycles.ShortCycle.fsListCount n k i A+R

theorem fsGap_append {n k i j R S : ℕ} {A B : List ℕ}
    (hA : fsGap n k i j A R) (hB : fsGap n k i j B S) :
    fsGap n k i j (A++B) (R+S) := by
  unfold fsGap at *
  rw [LSZTightCycles.ShortCycle.fsListCount_append,LSZTightCycles.ShortCycle.fsListCount_append]
  omega

theorem fsGap_segment {d N K c a m i j : ℕ} (hN : 0<N) (hKN : K<N)
    (hc : c<d) (hi : i<d*N) (hj : j<d*N) :
    fsGap (d*N) (d*K) i j (fsSegment d N K c a m) 1 := by
  unfold fsGap
  rw [fsListCount_segment,fsListCount_segment]
  exact fsSegment_balance hN hKN hc hi hj

theorem fsGap_segment_take {d N K c a m t i j : ℕ} (hN : 0<N) (hKN : K<N)
    (hc : c<d) (hi : i<d*N) (hj : j<d*N) :
    fsGap (d*N) (d*K) i j ((fsSegment d N K c a m).take t) 1 := by
  have E : (fsSegment d N K c a m).take t=fsSegment d N K c a (min t m) := by
    unfold fsSegment; rw [←List.map_take,List.take_range]
  rw [E]
  exact fsGap_segment hN hKN hc hi hj

theorem fsGap_segment_full {d N K c a i j : ℕ} (hN : 0<N) (hKN : K<N)
    (hc : c<d) (hi : i<d*N) (hj : j<d*N) :
    fsGap (d*N) (d*K) i j (fsSegment d N K c a N) 0 := by
  unfold fsGap
  rw [fsListCount_segment,fsListCount_segment,fsSegment_full hN hKN hc hi,
    fsSegment_full hN hKN hc hj]
  omega

theorem fsGap_flatMap_full_take {d N K i j t : ℕ} (a : ℕ→ℕ)
    (C : List ℕ) (hC : ∀ c∈C,c<d)
    (hN : 0<N) (hKN : K<N) (hi : i<d*N) (hj : j<d*N) :
    fsGap (d*N) (d*K) i j ((C.flatMap fun c=>fsSegment d N K c (a c) N).take t) 1 := by
  induction C generalizing t with
  | nil => simp [fsGap,LSZTightCycles.ShortCycle.fsListCount]
  | cons c C ih =>
    have hc : c<d := hC c (by simp)
    have hc' : ∀ x∈C,x<d := fun x hx=>hC x (by simp [hx])
    rw [List.flatMap_cons]
    by_cases h : t≤N
    · rw [List.take_append_of_le_length (by simpa only [fsSegment_length] using h)]
      exact fsGap_segment_take hN hKN hc hi hj
    · rw [List.take_append,List.take_of_length_le (by simp [fsSegment_length]; omega)]
      simpa only [fsSegment_length,Nat.zero_add] using
        fsGap_append (fsGap_segment_full (a:=a c) hN hKN hc hi hj)
          (ih (t:=t-N) hc')

theorem fsGap_smallFiller {d N K L i j t : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hi : i<d*N) (hj : j<d*N) :
    fsGap (d*N) (d*K) i j ((fsSmallFiller d N K L p).take t) 4 := by
  unfold fsSmallFiller
  rw [List.take_append,List.take_append,List.take_append]
  have H1 : fsGap (d*N) (d*K) i j ((fsSmallF1 d N K p).take t) 1 := by
    unfold fsSmallF1
    exact fsGap_segment_take hN hKN (by omega : 0<d) hi hj
  have H2 (s : ℕ) : fsGap (d*N) (d*K) i j ((fsSmallFB d N K p).take s) 1 := by
    unfold fsSmallFB
    exact fsGap_segment_take hN hKN (by omega : 1<d) hi hj
  have H3 (s : ℕ) : fsGap (d*N) (d*K) i j ((fsSmallNeutral d N K L p).take s) 1 := by
    unfold fsSmallNeutral
    apply fsGap_flatMap_full_take
    · intro c hc
      rw [List.mem_range'_1] at hc
      omega
    · exact hN
    · exact hKN
    · exact hi
    · exact hj
  have H4 (s : ℕ) : fsGap (d*N) (d*K) i j ((fsSmallF2 d N K p).take s) 1 := by
    unfold fsSmallF2
    exact fsGap_segment_take hN hKN (by omega : 0<d) hi hj
  exact fsGap_append (fsGap_append (fsGap_append H1 (H2 _)) (H3 _)) (H4 _)

theorem fsListCount_full_flatMap {d N K i : ℕ} (a : ℕ→ℕ) (C : List ℕ)
    (hC : ∀ c∈C,c<d) (hN : 0<N) (hKN : K<N) (hi : i<d*N) :
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (C.flatMap fun c=>fsSegment d N K c (a c) N)=C.length*K := by
  induction C with
  | nil => simp [LSZTightCycles.ShortCycle.fsListCount]
  | cons c C ih =>
    have hc := hC c (by simp)
    have hc' : ∀ x∈C,x<d := fun x hx=>hC x (by simp [hx])
    rw [List.flatMap_cons,LSZTightCycles.ShortCycle.fsListCount_append,fsListCount_segment,fsSegment_full hN hKN hc hi,ih hc']
    simp [Nat.succ_mul,Nat.add_comm]

theorem fsSmallFull_count {d N K L i : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hi : i<d*N) :
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallFull d N K L p)=d*K := by
  unfold fsSmallFull fsSmallNeutral
  rw [LSZTightCycles.ShortCycle.fsListCount_append,LSZTightCycles.ShortCycle.fsListCount_append,fsListCount_segment,
    fsListCount_segment,fsSegment_full hN hKN (by omega : 0<d) hi,
    fsSegment_full hN hKN (by omega : 1<d) hi,fsListCount_full_flatMap]
  · simp only [List.length_range']
    calc
      _ = (2+(d-2))*K := by ring
      _ = d*K := by rw [show 2+(d-2)=d by omega]
  · intro c hc
    rw [List.mem_range'_1] at hc
    omega
  · exact hN
  · exact hKN
  · exact hi

theorem fsSmallFiller_count {d N K L i : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hi : i<d*N)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N) :
    d*K-(p.α+p.β+p.γ+p.ζ)≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallFiller d N K L p) := by
  have H := fsSmallFull_count p hd hN hKN hi (L:=L)
  unfold fsSmallFull at H
  rw [fsSmallHParts d N K p hH,fsSmallBParts d N K p hB] at H
  simp only [LSZTightCycles.ShortCycle.fsListCount_append,LSZTightCycles.ShortCycle.fsListCount_reverse] at H
  unfold fsSmallFiller
  simp only [LSZTightCycles.ShortCycle.fsListCount_append]
  have H1 : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallHplus d N K p)≤p.α := by
    unfold fsSmallHplus LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [fsSegment_length])
  have H2 : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallHmid d N K p)≤p.β := by
    unfold fsSmallHmid LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [fsSegment_length])
  have H3 : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallBminus d N K p)≤p.γ := by
    unfold fsSmallBminus LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [List.length_reverse,fsSegment_length])
  have H4 : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallBmid d N K p)≤p.ζ := by
    unfold fsSmallBmid LSZTightCycles.ShortCycle.fsListCount
    exact (List.length_filter_le _ _).trans (by rw [List.length_reverse,fsSegment_length])
  omega

end LSZTightCycles.GeneralCycle
