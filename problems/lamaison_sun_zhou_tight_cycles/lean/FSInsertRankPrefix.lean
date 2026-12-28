module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSInsertPrefix
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- Apply the exact rank-count lemma to any certified splitting of the full order. -/
theorem fsRank_count_of_split {n k : ℕ} (hn : k ≤ n) {O A B : List ℕ}
    (v i : Fin n) (hAB : O=A++v.val::B)
    (hnd : O.Nodup) (hbound : ∀ x∈O,x < n) :
    rankCount (LSZTightCycles.ShortCycle.fsRank O) (edge k i) v=LSZTightCycles.ShortCycle.fsListCount n k i.val A := by
  have ha : ∀ x∈A,x<n := by
    intro x hx
    apply hbound x
    rw [hAB]
    exact List.mem_append_left _ hx
  exact hAB.symm ▸ LSZTightCycles.ShortCycle.fsRank_count_prefix hn v i (hAB ▸ hnd) ha

theorem fsInsertTwo_filler_rankCount {n k : ℕ} (hn : k ≤ n)
    (B0 F X Y H0 : List ℕ) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < F.length)
    (v i : Fin n) (hv : F[q]=v.val)
    (hnd : (B0++fsInsertTwo F X Y s t++H0).Nodup)
    (hbound : ∀ x∈B0++fsInsertTwo F X Y s t++H0,x < n) :
    rankCount (LSZTightCycles.ShortCycle.fsRank (B0++fsInsertTwo F X Y s t++H0)) (edge k i) v=
      LSZTightCycles.ShortCycle.fsListCount n k i.val B0+LSZTightCycles.ShortCycle.fsListCount n k i.val (F.take q)+
        (if s ≤ q then LSZTightCycles.ShortCycle.fsListCount n k i.val X else 0)+
        (if t ≤ q then LSZTightCycles.ShortCycle.fsListCount n k i.val Y else 0) := by
  let p : ℕ→Bool := fun a=>decide (LSZTightCycles.ShortCycle.fsInWindow n k i.val a)
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_filler_outer_prefix B0 F X Y H0 s t q hs ht hq p
  rw [hv] at hAB
  rw [fsRank_count_of_split hn v i hAB hnd hbound]
  exact hc

theorem fsInsertTwo_X_rankCount {n k : ℕ} (hn : k ≤ n)
    (B0 F X Y H0 : List ℕ) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < X.length)
    (v i : Fin n) (hv : X[q]=v.val)
    (hnd : (B0++fsInsertTwo F X Y s t++H0).Nodup)
    (hbound : ∀ x∈B0++fsInsertTwo F X Y s t++H0,x < n) :
    rankCount (LSZTightCycles.ShortCycle.fsRank (B0++fsInsertTwo F X Y s t++H0)) (edge k i) v=
      LSZTightCycles.ShortCycle.fsListCount n k i.val B0+LSZTightCycles.ShortCycle.fsListCount n k i.val (F.take s)+
        LSZTightCycles.ShortCycle.fsListCount n k i.val (X.take q)+
        (if t < s then LSZTightCycles.ShortCycle.fsListCount n k i.val Y else 0) := by
  let p : ℕ→Bool := fun a=>decide (LSZTightCycles.ShortCycle.fsInWindow n k i.val a)
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_X_outer_prefix B0 F X Y H0 s t q hs ht hq p
  rw [hv] at hAB
  rw [fsRank_count_of_split hn v i hAB hnd hbound]
  exact hc

theorem fsInsertTwo_Y_rankCount {n k : ℕ} (hn : k ≤ n)
    (B0 F X Y H0 : List ℕ) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < Y.length)
    (v i : Fin n) (hv : Y[q]=v.val)
    (hnd : (B0++fsInsertTwo F X Y s t++H0).Nodup)
    (hbound : ∀ x∈B0++fsInsertTwo F X Y s t++H0,x < n) :
    rankCount (LSZTightCycles.ShortCycle.fsRank (B0++fsInsertTwo F X Y s t++H0)) (edge k i) v=
      LSZTightCycles.ShortCycle.fsListCount n k i.val B0+LSZTightCycles.ShortCycle.fsListCount n k i.val (F.take t)+
        LSZTightCycles.ShortCycle.fsListCount n k i.val (Y.take q)+
        (if s ≤ t then LSZTightCycles.ShortCycle.fsListCount n k i.val X else 0) := by
  let p : ℕ→Bool := fun a=>decide (LSZTightCycles.ShortCycle.fsInWindow n k i.val a)
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_Y_outer_prefix B0 F X Y H0 s t q hs ht hq p
  rw [hv] at hAB
  rw [fsRank_count_of_split hn v i hAB hnd hbound]
  exact hc


end LSZTightCycles.GeneralCycle
