module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainGeometry
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCAdjacentRank
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle Finset

def fsRank (L : List ℕ) (v : ℕ) : ℕ := L.idxOf v + 1

def fsListCount (n k i : ℕ) (L : List ℕ) : ℕ :=
  (L.filter (fun v => decide (fsInWindow n k i v))).length

theorem fsListCount_append (n k i : ℕ) (A B : List ℕ) :
    fsListCount n k i (A++B)=fsListCount n k i A+fsListCount n k i B := by
  simp [fsListCount]

theorem fsListCount_reverse (n k i : ℕ) (L : List ℕ) :
    fsListCount n k i L.reverse=fsListCount n k i L := by
  simp [fsListCount,List.filter_reverse]

theorem fsList_cover {n : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hlen : L.length=n) (hbound : ∀ v∈L,v<n) (v : Fin n) : v.val∈L := by
  have E : L.toFinset=range n := by
    apply eq_of_subset_of_card_le
    · intro u hu
      exact mem_range.mpr (hbound _ (List.mem_toFinset.mp hu))
    · rw [List.toFinset_card_of_nodup hnd,hlen,card_range]
  apply List.mem_toFinset.mp
  rw [E,mem_range]
  exact v.isLt

theorem fsRank_order {n : ℕ} {L : List ℕ} (hnd : L.Nodup)
    (hlen : L.length=n) (hbound : ∀ v∈L,v<n) :
    RankOrder n (fsRank L) := by
  have hcov := fsList_cover hnd hlen hbound
  constructor
  · intro i
    have := List.idxOf_lt_length_of_mem (hcov i)
    unfold fsRank
    omega
  · intro i j h
    apply Fin.ext
    have hi := List.idxOf_lt_length_of_mem (hcov i)
    have hj := List.idxOf_lt_length_of_mem (hcov j)
    have H : L.idxOf i.val=L.idxOf j.val := by
      change L.idxOf i.val+1=L.idxOf j.val+1 at h
      omega
    have H' : (⟨L.idxOf i.val,hi⟩ : Fin L.length)=⟨L.idxOf j.val,hj⟩ := Fin.ext H
    exact (List.getElem_idxOf hi).symm.trans ((congrArg L.get H').trans (List.getElem_idxOf hj))

theorem fs_window_edge {n k : ℕ} (hn : k≤n) (i v : Fin n) :
    fsInWindow n k i.val v.val ↔ v∈edge k i := by
  rw [mem_edge hn]
  have hi := i.isLt
  have hv := v.isLt
  unfold fsInWindow LSZTightCycles.GeneralCycle.dist
  by_cases H : i.val≤v.val
  · rw [ite_eq_left H,Nat.mod_eq_sub_mod (by omega : n≤v.val+n-i.val),
      Nat.mod_eq_of_lt (by omega : v.val+n-i.val-n<n)]
    omega
  · rw [ite_eq_right H,Nat.mod_eq_of_lt (by omega : v.val+n-i.val<n)]
    omega

theorem fsRank_idx_prefix {A B : List ℕ} {v : ℕ} (hnd : (A++v::B).Nodup) :
    fsRank (A++v::B) v=A.length+1 := by
  have hv : v∉A := by
    intro H
    exact (List.nodup_append.mp hnd).2.2 _ H _ (by simp) rfl
  simp [fsRank,List.idxOf_append_of_notMem hv]

theorem fsRank_count_prefix {n k : ℕ} (hn : k≤n)
    {A B : List ℕ} (v i : Fin n)
    (hnd : (A++v.val::B).Nodup) (hbound : ∀ x∈A,x<n) :
    rankCount (fsRank (A++v.val::B)) (edge k i) v=fsListCount n k i.val A := by
  have hdA : A.Nodup := (List.nodup_append.mp hnd).1
  let S := (edge k i).filter (fun u => fsRank (A++v.val::B) u.val < fsRank (A++v.val::B) v.val)
  have he : S.image Fin.val=(A.filter (fun x => decide (fsInWindow n k i.val x))).toFinset := by
    ext x
    simp only [mem_image,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨hue,hur⟩ := mem_filter.mp hu
      refine ⟨?_,(fs_window_edge hn i u).2 hue⟩
      rw [fsRank_idx_prefix hnd] at hur
      unfold fsRank at hur
      exact (List.prefix_append A (v.val::B)).mem_iff_idxOf_lt_length _ |>.2 (by omega)
    · rintro ⟨hx,hxw⟩
      let u : Fin n := ⟨x,hbound _ hx⟩
      refine ⟨u,mem_filter.mpr ⟨(fs_window_edge hn i u).1 hxw,?_⟩,rfl⟩
      rw [fsRank_idx_prefix hnd]
      have h := (List.prefix_append A (v.val::B)).mem_iff_idxOf_lt_length x |>.1 hx
      unfold fsRank
      change (A++v.val::B).idxOf x+1<A.length+1
      omega
  have hecard := congrArg Finset.card he
  rw [card_image_of_injective S Fin.val_injective,List.toFinset_card_of_nodup (hdA.filter _)] at hecard
  exact hecard

theorem fsRank_adjacent {A B : List ℕ} {x y : ℕ}
    (hnd : (A++x::y::B).Nodup) :
    fsRank (A++x::y::B) x+1=fsRank (A++x::y::B) y := by
  rw [fsRank_idx_prefix hnd]
  have hnd' : ((A++[x])++y::B).Nodup := by simpa using hnd
  have H := fsRank_idx_prefix hnd'
  simpa using H.symm

end LSZTightCycles.ShortCycle
