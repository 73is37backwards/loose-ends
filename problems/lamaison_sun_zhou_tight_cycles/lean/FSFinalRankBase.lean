module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

theorem fs_mem_edge {n k : ℕ} (hn : k ≤ n) (i x : Fin n) :
    x∈edge k i ↔ (i.val ≤ x.val ∧ x.val < i.val+k) ∨
      (x.val < i.val ∧ n+x.val < i.val+k) := by
  rw [mem_edge hn]
  unfold dist
  split_ifs  <;> omega

theorem fs_rank_top {n k : ℕ} (hn : k ≤ n) (P : ℕ→ℕ)
    (i v : Fin n) (hv : v∈edge k i)
    (hmax : ∀ x∈edge k i,x ≠ v → P x.val < P v.val) :
    rankCount P (edge k i) v+1=k := by
  have E : (edge k i).filter (fun x=>P x.val < P v.val)=(edge k i).erase v := by
    ext x
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨hx,hp⟩
      refine ⟨?_,hx⟩
      intro he;subst x;omega
    · rintro ⟨he,hx⟩
      exact ⟨hx,hmax x hx he⟩
  unfold rankCount
  rw [E,card_erase_of_mem hv,edge_card hn]
  have hk : 0 < k := by
    have H := card_pos.mpr ⟨v,hv⟩
    rwa [edge_card hn] at H
  omega

theorem fs_rank_bottom {n k : ℕ} (P : ℕ→ℕ)
    (i v : Fin n) (hmin : ∀ x∈edge k i,P v.val ≤ P x.val) :
    rankCount P (edge k i) v+1=1 := by
  have E : (edge k i).filter (fun x=>P x.val < P v.val)=∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    rintro ⟨hx,hp⟩
    exact (not_lt_of_ge (hmin x hx)) hp
  simp [rankCount,E]

theorem fs_rank_below {n k : ℕ} (hn : k ≤ n) (P : ℕ→ℕ)
    (i v w : Fin n) (hv : v∈edge k i) (hw : w∈edge k i)
    (hp : P v.val < P w.val) : rankCount P (edge k i) v+1 < k := by
  have hne : w ≠ v := by intro H;subst w;omega
  have hsub : (edge k i).filter (fun x=>P x.val < P v.val)⊆((edge k i).erase v).erase w := by
    intro x hx
    obtain ⟨hxE,hxP⟩ := mem_filter.mp hx
    apply mem_erase.mpr
    refine ⟨?_,mem_erase.mpr ⟨?_,hxE⟩⟩
    · intro H;subst x;omega
    · intro H;subst x;omega
  have hcard := card_le_card hsub
  change _  ≤  (((edge k i).erase v).erase w).card at hcard
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hw⟩),card_erase_of_mem hv,edge_card hn] at hcard
  have hpos : 2 ≤ k := by
    have H : ({v,w}:Finset (Fin n))⊆edge k i := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl  <;> assumption
    have H' := card_le_card H
    simpa [hne,hne.symm,edge_card hn] using H'
  unfold rankCount
  omega

theorem fs_rankPair_common_max {n k : ℕ} (hk : 3 ≤ k) (hn : k+2 ≤ n)
    (P : ℕ→ℕ) (i w : Fin n)
    (hw1 : w∈edge k i) (hw2 : w∈edge k (next i))
    (h1 : P i.val < P w.val) (h2 : P (incoming k i).val < P w.val) :
    1  ≤  (rankPair k P i).1 ∧ (rankPair k P i).1 < k ∧
      1  ≤  (rankPair k P i).2 ∧ (rankPair k P i).2 < k := by
  have H1 := fs_rank_below (by omega : k ≤ n) P i i w (current_mem hk hn i) hw1 h1
  have H2 := fs_rank_below (by omega : k ≤ n) P (next i) (incoming k i) w (incoming_mem hk hn i) hw2 h2
  unfold rankPair
  omega

theorem fs_val_next {n : ℕ} (i : Fin n) :
    (next i).val=if i.val+1 < n then i.val+1 else 0 := by
  have hi := i.isLt
  have H : (next i).val=(i.val+1)%n := rfl
  by_cases h : i.val+1 < n
  · rw [H,Nat.mod_eq_of_lt h,ite_eq_left h]
  · have he : i.val+1=n := by omega
    rw [H,he,Nat.mod_self]; simp

/-- Every nonfinal vertex in a window containing a rank-n maximum has smaller rank. -/
theorem fs_less_than_top {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P)
    (v w : Fin n) (hw : P w.val=n) (hne : v ≠ w) :
    P v.val < P w.val := by
  have H := (hP.1 v).2
  have H' : P v.val ≠ P w.val := fun h=>hne (hP.2 h)
  omega

theorem fs_less_than_second {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P)
    (v w z : Fin n) (hz : P z.val=n) (hw : P w.val=n-1)
    (hne : v ≠ w) (hne' : v ≠ z) :
    P v.val < P w.val := by
  have H := (hP.1 v).2
  have H' : P v.val ≠ P w.val := fun h=>hne (hP.2 h)
  have H'' : P v.val ≠ P z.val := fun h=>hne' (hP.2 h)
  omega

theorem fs_less_than_third {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P)
    (v w y z : Fin n) (hz : P z.val=n) (hy : P y.val=n-1)
    (hw : P w.val=n-2) (hne : v ≠ w) (hney : v ≠ y) (hnez : v ≠ z) :
    P v.val < P w.val := by
  have H := (hP.1 v).2
  have H' : P v.val ≠ P w.val := fun h=>hne (hP.2 h)
  have H'' : P v.val ≠ P y.val := fun h=>hney (hP.2 h)
  have H''' : P v.val ≠ P z.val := fun h=>hnez (hP.2 h)
  omega

theorem fs_ge_first {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P)
    (v w : Fin n) (hw : P w.val=1) : P w.val ≤ P v.val := by
  have H := (hP.1 v).1
  omega

theorem fs_ge_second {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P)
    (v w z : Fin n) (hz : P z.val=1) (hw : P w.val=2) (hne : v ≠ z) :
    P w.val ≤ P v.val := by
  have H := (hP.1 v).1
  have H' : P v.val ≠ P z.val := fun h=>hne (hP.2 h)
  omega

theorem fs_ge_third {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P)
    (v w y z : Fin n) (hz : P z.val=1) (hy : P y.val=2)
    (hw : P w.val=3) (hney : v ≠ y) (hnez : v ≠ z) :
    P w.val ≤ P v.val := by
  have H := (hP.1 v).1
  have H' : P v.val ≠ P y.val := fun h=>hney (hP.2 h)
  have H'' : P v.val ≠ P z.val := fun h=>hnez (hP.2 h)
  omega

end LSZTightCycles.GeneralCycle
