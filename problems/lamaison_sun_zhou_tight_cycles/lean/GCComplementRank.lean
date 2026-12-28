module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

/-- The order ranks are a permutation of the integers 1,...,2m+1. -/
theorem fullRankSet {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P) :
    (univ : Finset (Fin n)).image (fun i=>P i.val) = Icc 1 (n) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr (hP.1 i)
  · rw [card_image_of_injective _ hP.2,card_univ,Fintype.card_fin,Nat.card_Icc]
    omega

/-- Rank among all vertices is the assigned permutation rank minus one. -/
theorem rankCount_univ {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P) (v : Fin n) :
    rankCount P univ v+1=P v.val := by
  have hset : ((univ : Finset (Fin n)).filter (fun u=>P u.val<P v.val)).image (fun i=>P i.val) = Ico 1 (P v.val) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_Ico.mpr ⟨(hP.1 i).1,(mem_filter.mp hi).2⟩
    · intro ha
      have ha' := mem_Ico.mp ha
      have H : a ∈ Icc 1 (n) := mem_Icc.mpr ⟨ha'.1,by have := (hP.1 v).2; omega⟩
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
theorem rankCount_erase_add {n : ℕ} (P : ℕ→ℕ) (e : Finset (Fin n))
    (u v : Fin n) (hu : u∈e) :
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

theorem edge_complement_two {n k : ℕ} (h : n=k+2) (i : Fin n) :
    edge k i = ((univ : Finset (Fin n)).erase (step i k)).erase (step i (k+1)) := by
  apply Finset.ext
  intro x
  have hd := dist_lt i x
  have h1 : x=step i k ↔ dist i x=k := by
    constructor
    · intro he; rw [he,dist_step i (by omega)]
    · intro he; rw [←he,step_dist]
  have h2 : x=step i (k+1) ↔ dist i x=k+1 := by
    constructor
    · intro he; rw [he,dist_step i (by omega)]
    · intro he; rw [←he,step_dist]
  simp only [mem_edge (by omega : k≤n),mem_erase,mem_univ,and_true]
  change dist i x<k ↔ ¬x=step i (k+1) ∧ ¬x=step i k
  rw [h1,h2]
  omega

theorem rankCount_edge_two {n k : ℕ} (h : n=k+2) {P : ℕ→ℕ} (hP : RankOrder n P) (i v : Fin n) :
    rankCount P (edge k i) v+1 =
       P v.val - (if P (step i k).val<P v.val then 1 else 0) -
         (if P (step i (k+1)).val<P v.val then 1 else 0) := by
  rw [edge_complement_two h]
  have h0 := rankCount_univ hP v
  have h1 := rankCount_erase_add P univ (step i k) v (mem_univ _)
  have he : step i (k+1)≠step i k := by
    intro he
    have := step_inj i (a:=k+1) (b:=k) (by omega) (by omega) he
    omega
  have h2 := rankCount_erase_add P (univ.erase (step i k)) (step i (k+1)) v (mem_erase.mpr ⟨he,mem_univ _⟩)
  omega

theorem rankPair_two {n k : ℕ} (hk : 3≤k) (h : n=k+2)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n) :
    rankPair k P i =
      (P i.val-(if P (step i k).val<P i.val then 1 else 0)-
          (if P (step i (k+1)).val<P i.val then 1 else 0),
       P (step i k).val-(if P (step i (k+1)).val<P (step i k).val then 1 else 0)-
          (if P i.val<P (step i k).val then 1 else 0)) := by
  have h1 : step (next i) k=step i (k+1) := by
    have H := dist_step_step i (a:=1) (b:=k+1) (by omega) (by omega)
    rw [ite_eq_left (by omega : 1≤k+1)] at H
    have H' : dist (next i) (step i (k+1))=k := by unfold next; omega
    exact (congrArg (step (next i)) H').symm.trans (step_dist (next i) (step i (k+1)))
  have h2 : step (next i) (k+1)=i := by
    have H := dist_step_step i (a:=1) (b:=0) (by omega) (by omega)
    rw [step_zero,ite_eq_right (by omega : ¬1≤0)] at H
    have H' : dist (next i) i=k+1 := by unfold next; omega
    exact (congrArg (step (next i)) H').symm.trans (step_dist (next i) i)
  unfold rankPair
  rw [rankCount_edge_two h hP i i,rankCount_edge_two h hP (next i) (incoming k i),h1,h2]
  rfl

/-- Count lower ranks in the omitted cyclic interval, exactly. -/
theorem rankAt_omitted {n k : ℕ} (hn : k≤n) {P : ℕ→ℕ}
    (hP : RankOrder n P) (i : Fin n) (a : ℕ) :
    rankAt n k P i.val a =
      P ((i.val+a)%n) -
        ((Ico k n).filter (fun b=>P ((i.val+b)%n)<P ((i.val+a)%n))).card := by
  let L := (range k).filter (fun b=>P ((i.val+b)%n)<P ((i.val+a)%n))
  let R := (Ico k n).filter (fun b=>P ((i.val+b)%n)<P ((i.val+a)%n))
  let F := (range n).filter (fun b=>P ((i.val+b)%n)<P ((i.val+a)%n))
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hL hR
    have h1 := mem_range.mp (mem_filter.mp hL).1
    have h2 := (mem_Ico.mp (mem_filter.mp hR).1).1
    omega
  have hF : L∪R=F := by
    apply Finset.ext
    intro x
    simp only [L,R,F,mem_union,mem_filter,mem_range,mem_Ico]
    omega
  have hcard : F.card=L.card+R.card := by rw [←hF,card_union_of_disjoint hdis]
  have hAll : F.card+1=P ((i.val+a)%n) := by
    have H := rankAt_actual (k:=n) (by omega) P i a
    have he : edge n i=univ := by
      apply Finset.ext
      intro x
      simp only [mem_edge (le_refl n),mem_univ,iff_true]
      exact dist_lt i x
    rw [he,rankCount_univ hP] at H
    exact H
  unfold rankAt
  change L.card+1=P ((i.val+a)%n)-R.card
  omega


end LSZTightCycles.GeneralCycle
