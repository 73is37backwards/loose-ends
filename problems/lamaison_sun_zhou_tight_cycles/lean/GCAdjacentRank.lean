module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCComplementRank
@[expose] public section
namespace LSZTightCycles.GeneralCycle

theorem rankPair_adjacent_numeric {n k : ℕ} (hk : 3 ≤ k) (hn : k+2≤n)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n)
    (h : P i.val+1=P (incoming k i).val ∨ P (incoming k i).val+1=P i.val) :
    (rankPair k P i).1=(rankPair k P i).2 := by
  let j := incoming k i
  have H1 := rankCount_erase_add P (edge k i) i i (current_mem hk hn i)
  have H2 := rankCount_erase_add P (edge k (next i)) j j (incoming_mem hk hn i)
  simp only [lt_irrefl,ite_false,Nat.add_zero] at H1 H2
  change rankCount P (shadow k i i) i=rankCount P (edge k i) i at H1
  change rankCount P (shadow k (next i) j) j=rankCount P (edge k (next i)) j at H2
  rw [←consecutive_shadow_eq hk hn i] at H2
  change rankCount P (edge k i) i+1=rankCount P (edge k (next i)) j+1
  rw [←H1,←H2]
  congr 1
  unfold rankCount
  congr 1
  ext x
  simp only [Finset.mem_filter,and_congr_right_iff]
  intro hx
  have hxi : x≠i := by
    exact (Finset.mem_erase.mp hx).1
  have hxj : x≠j := by
    rw [consecutive_shadow_eq hk hn i] at hx
    exact (Finset.mem_erase.mp hx).1
  have hPi : P x.val≠P i.val := fun H=>hxi (hP.2 H)
  have hPj : P x.val≠P j.val := fun H=>hxj (hP.2 H)
  change P i.val+1=P j.val ∨ P j.val+1=P i.val at h
  rcases h with H|H <;> omega
end LSZTightCycles.GeneralCycle
