module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCColoringBase
@[expose] public section

namespace LSZTightCycles.ShortCycle
open Finset

def coord (m : ℕ) (hm : 2 ≤ m) (a : ℕ) : Fin (CycleK m) :=
  ⟨(a-1) % CycleK m, Nat.mod_lt _ (by unfold CycleK; omega)⟩

def ocoord (m : ℕ) (hm : 2 ≤ m) (rev : Bool) (a : ℕ) : Fin (CycleK m) :=
  coord m hm (if rev then CycleK m+1-a else a)

theorem coord_val (m : ℕ) (hm : 2 ≤ m) {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ CycleK m) :
    (coord m hm a).val = a-1 := by
  change (a-1)%CycleK m=a-1
  exact Nat.mod_eq_of_lt (by omega)

theorem ocoord_inj (m : ℕ) (hm : 2 ≤ m) (rev : Bool) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ CycleK m) (hb : 1 ≤ b) (hb' : b ≤ CycleK m)
    (he : ocoord m hm rev a=ocoord m hm rev b) : a=b := by
  have h := congrArg Fin.val he
  cases rev <;> simp only [ocoord, Bool.false_eq_true, ite_false, ite_true] at h
  · rw [coord_val m hm ha ha', coord_val m hm hb hb'] at h; omega
  · rw [coord_val m hm (by omega : 1 ≤ CycleK m+1-a) (by omega),coord_val m hm (by omega : 1 ≤ CycleK m+1-b) (by omega)] at h; omega

theorem ocoord_surj (m : ℕ) (hm : 2 ≤ m) (rev : Bool) (j : Fin (CycleK m)) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ CycleK m ∧ ocoord m hm rev a=j := by
  have hj := j.isLt
  cases rev
  · refine ⟨j.val+1,by omega,by omega,?_⟩
    apply Fin.ext
    simp only [ocoord,Bool.false_eq_true,ite_false]
    rw [coord_val m hm (by omega) (by omega)]
    omega
  · refine ⟨CycleK m-j.val,by omega,by omega,?_⟩
    apply Fin.ext
    simp only [ocoord,ite_true]
    rw [coord_val m hm (by omega) (by omega)]
    omega

/-- The order ranks are a permutation of the integers 1,...,2m+1. -/
theorem fullRankSet {m : ℕ} {P : ℕ→ℕ} (hP : RankOrder m P) :
    (univ : Finset (CycleV m)).image (fun i=>P i.val) = Icc 1 (2*m+1) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr (hP.1 i)
  · rw [card_image_of_injective _ hP.2,card_univ,Fintype.card_fin,Nat.card_Icc]
    omega

/-- Rank among all vertices is the assigned permutation rank minus one. -/
theorem rankCount_univ {m : ℕ} {P : ℕ→ℕ} (hP : RankOrder m P) (v : CycleV m) :
    rankCount P univ v+1=P v.val := by
  have hset : ((univ : Finset (CycleV m)).filter (fun u=>P u.val<P v.val)).image (fun i=>P i.val) = Ico 1 (P v.val) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_Ico.mpr ⟨(hP.1 i).1,(mem_filter.mp hi).2⟩
    · intro ha
      have ha' := mem_Ico.mp ha
      have H : a ∈ Icc 1 (2*m+1) := mem_Icc.mpr ⟨ha'.1,by have := (hP.1 v).2; omega⟩
      rw [←fullRankSet hP] at H
      obtain ⟨i,_,hi⟩ := mem_image.mp H
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [hi] using ha'.2⟩,hi⟩
  have he := congrArg card hset
  rw [card_image_of_injective _ hP.2,Nat.card_Ico] at he
  unfold rankCount
  have := (hP.1 v).1
  omega

/-- Removing one vertex decreases the deleted-vertex rank by exactly the
comparison indicator, with no truncation loss. -/
theorem rankCount_erase_add {m : ℕ} (P : ℕ→ℕ) (e : Finset (CycleV m))
    (u v : CycleV m) (hu : u∈e) :
    rankCount P (e.erase u) v + (if P u.val<P v.val then 1 else 0) = rankCount P e v := by
  by_cases h : P u.val<P v.val
  · have H : (e.erase u).filter (fun x=>P x.val<P v.val) =
        (e.filter (fun x=>P x.val<P v.val)).erase u := by ext x; simp [and_left_comm,and_comm]
    unfold rankCount
    rw [H,ite_eq_left h,card_erase_of_mem (mem_filter.mpr ⟨hu,h⟩)]
    have hp : 0 < (e.filter (fun x=>P x.val<P v.val)).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩⟩
    omega
  · have H : (e.erase u).filter (fun x=>P x.val<P v.val) = e.filter (fun x=>P x.val<P v.val) := by
      ext x
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨⟨_,hx⟩,hp⟩; exact ⟨hx,hp⟩
      · rintro ⟨hx,hp⟩
        refine ⟨⟨?_,hx⟩,hp⟩
        intro hh; subst x; exact h hp
    simp [rankCount,H,h]

/-- Rank among the cycle edge from the full permutation and the two omitted vertices. -/
theorem rankCount_cycleEdge {m : ℕ} (hm : 2 ≤ m) {P : ℕ→ℕ} (hP : RankOrder m P)
    (i v : CycleV m) :
    rankCount P (cycleEdge i) v+1 =
      P v.val - (if P (cycPrev i).val<P v.val then 1 else 0) -
        (if P (cycPrev (cycPrev i)).val<P v.val then 1 else 0) := by
  have h0 := rankCount_univ hP v
  have h1 := rankCount_erase_add P univ (cycPrev i) v (mem_univ _)
  have h2 := rankCount_erase_add P (univ.erase (cycPrev i)) (cycPrev (cycPrev i)) v
    (by simp [cycPrev_ne hm (cycPrev i)])
  unfold cycleEdge
  omega

/-- On each cycle edge, deleted-vertex ranks are injective (strict order by P). -/
theorem rankIdx_injective {m : ℕ} (hm : 2 ≤ m) {P : ℕ→ℕ} (hP : RankOrder m P) (i : CycleV m) :
    Function.Injective (fun v : {v : CycleV m // v∈cycleEdge i} => rankIdx hm P i v.val v.property) := by
  intro u v he
  by_contra hn
  have hv : u.val≠v.val := fun h=>hn (Subtype.ext h)
  have hPne : P u.val.val ≠ P v.val.val := fun h=>hv (hP.2 h)
  have hc := congrArg Fin.val he
  change rankCount P (cycleEdge i) u.val = rankCount P (cycleEdge i) v.val at hc
  have hlt (a b : {v : CycleV m // v∈cycleEdge i}) (hab : P a.val.val<P b.val.val) :
      rankCount P (cycleEdge i) a.val < rankCount P (cycleEdge i) b.val := by
    unfold rankCount
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hx,hh⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,lt_trans hh hab⟩
    · intro h
      have H : a.val∈(cycleEdge i).filter (fun x=>P x.val<P b.val.val) := mem_filter.mpr ⟨a.property,hab⟩
      rw [←h] at H
      exact (Nat.lt_irrefl _) (mem_filter.mp H).2
  rcases Nat.lt_or_gt_of_ne hPne with h|h
  · have := hlt u v h; omega
  · have := hlt v u h; omega

/-- Deleted-vertex ranks exhaust all k coordinates of the edge. -/
theorem rankIdx_bijective {m : ℕ} (hm : 2 ≤ m) {P : ℕ→ℕ} (hP : RankOrder m P) (i : CycleV m) :
    Function.Bijective (fun v : {v : CycleV m // v∈cycleEdge i} => rankIdx hm P i v.val v.property) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨rankIdx_injective hm hP i,?_⟩
  rw [Fintype.card_coe,cycleEdge_card hm i,Fintype.card_fin]

/-- Reverse every total order rank. -/
def reverseRank (m : ℕ) (P : ℕ→ℕ) : ℕ→ℕ := fun i=>2*m+2-P i

theorem reverseRank_order {m : ℕ} {P : ℕ→ℕ} (hP : RankOrder m P) : RankOrder m (reverseRank m P) := by
  constructor
  · intro i; have := hP.1 i; unfold reverseRank; omega
  · intro i j h; have hi := hP.1 i; have hj := hP.1 j
    apply hP.2
    change 2*m+2-P i.val=2*m+2-P j.val at h
    change P i.val=P j.val
    omega

/-- Reversal of total order reflects the zero-based coordinate of any deleted vertex. -/
theorem rankCount_reverse {m : ℕ} (hm : 2 ≤ m) {P : ℕ→ℕ} (hP : RankOrder m P)
    (i v : CycleV m) (hv : v∈cycleEdge i) :
    rankCount (reverseRank m P) (cycleEdge i) v + rankCount P (cycleEdge i) v + 1 = CycleK m := by
  let E := cycleEdge i
  let S := E.filter (fun u=>P u.val<P v.val)
  have hle : S⊆E.erase v := by
    intro x hx
    obtain ⟨hx,hxx⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_,hx⟩
    intro h; subst x; exact (Nat.lt_irrefl _) hxx
  have he : E.filter (fun u=>reverseRank m P u.val<reverseRank m P v.val) = (E.erase v)\S := by
    apply Finset.ext
    intro x
    have hx := hP.1 x; have hv' := hP.1 v
    constructor
    · intro h
      obtain ⟨hxE,hh⟩ := Finset.mem_filter.mp h
      change 2*m+2-P x.val < 2*m+2-P v.val at hh
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,hxE⟩,?_⟩
      · intro hxv; subst x; omega
      · intro hs
        have hxx := (Finset.mem_filter.mp hs).2
        omega
    · intro h
      obtain ⟨he,hnot⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hxv,hxE⟩ := Finset.mem_erase.mp he
      have hn : P x.val ≠ P v.val := fun h=>hxv (hP.2 h)
      have hnl : ¬ P x.val<P v.val := fun h=>hnot (Finset.mem_filter.mpr ⟨hxE,h⟩)
      refine Finset.mem_filter.mpr ⟨hxE,?_⟩
      change 2*m+2-P x.val < 2*m+2-P v.val
      omega
  have hc := card_sdiff_add_card_eq_card hle
  have hd : (E.erase v).card+1=CycleK m := by
    rw [card_erase_of_mem hv]
    rw [cycleEdge_card hm i]
    unfold CycleK; omega
  unfold rankCount
  change (E.filter _).card + S.card + 1 = CycleK m
  rw [he]
  omega


end LSZTightCycles.ShortCycle
