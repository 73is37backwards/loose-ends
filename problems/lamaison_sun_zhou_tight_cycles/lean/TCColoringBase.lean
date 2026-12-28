module
public import Mathlib
@[expose] public section

namespace LSZTightCycles.ShortCycle

open Finset

/-- The vertex and tuple coordinate types for width 2m−1 and cycle size 2m+1. -/
abbrev CycleV (m : ℕ) := Fin (2*m+1)
abbrev CycleK (m : ℕ) := 2*m-1

def cycPrev {m : ℕ} (i : CycleV m) : CycleV m :=
  ⟨if i.val=0 then 2*m else i.val-1, by have := i.isLt; split <;> omega⟩

def cycNext {m : ℕ} (i : CycleV m) : CycleV m :=
  ⟨if i.val=2*m then 0 else i.val+1, by have := i.isLt; split <;> omega⟩

@[simp] theorem cycPrev_next {m : ℕ} (i : CycleV m) : cycPrev (cycNext i)=i := by
  apply Fin.ext
  have := i.isLt
  change (if (if i.val=2*m then 0 else i.val+1)=0 then 2*m else (if i.val=2*m then 0 else i.val+1)-1)=i.val
  by_cases hh : i.val=2*m <;> simp [hh]

@[simp] theorem cycNext_prev {m : ℕ} (i : CycleV m) : cycNext (cycPrev i)=i := by
  apply Fin.ext
  have := i.isLt
  change (if (if i.val=0 then 2*m else i.val-1)=2*m then 0 else (if i.val=0 then 2*m else i.val-1)+1)=i.val
  split_ifs <;> omega

theorem cycPrev_injective {m : ℕ} : Function.Injective (@cycPrev m) := by
  intro i j h; simpa using congrArg cycNext h

theorem cycPrev_ne {m : ℕ} (hm : 2 ≤ m) (i : CycleV m) : cycPrev i ≠ i := by
  intro h; have h' := congrArg Fin.val h
  have := i.isLt
  change (if i.val=0 then 2*m else i.val-1)=i.val at h'
  split_ifs at h' <;> omega

theorem cycPrev_twice_ne {m : ℕ} (hm : 2 ≤ m) (i : CycleV m) : cycPrev (cycPrev i) ≠ i := by
  intro h; have h' := congrArg Fin.val h
  have := i.isLt
  change (if (if i.val=0 then 2*m else i.val-1)=0 then 2*m else (if i.val=0 then 2*m else i.val-1)-1)=i.val at h'
  split_ifs at h' <;> omega

/-- Edge i of the tight cycle is the complement of the two previous vertices;
its cyclic listing is i,i+1,...,i+(2m−2). -/
def cycleEdge {m : ℕ} (i : CycleV m) : Finset (CycleV m) :=
    (univ.erase (cycPrev i)).erase (cycPrev (cycPrev i))

theorem mem_cycleEdge {m : ℕ} {i v : CycleV m} :
    v ∈ cycleEdge i ↔ v≠cycPrev i ∧ v≠cycPrev (cycPrev i) := by simp [cycleEdge,and_comm]

theorem cycleEdge_card {m : ℕ} (hm : 2 ≤ m) (i : CycleV m) :
    (cycleEdge i).card = CycleK m := by
  unfold cycleEdge
  rw [card_erase_of_mem (by simp [cycPrev_ne hm (cycPrev i)]),card_erase_of_mem (by simp),card_univ,Fintype.card_fin]
  unfold CycleK
  omega

theorem cycleEdge_current_mem {m : ℕ} (hm : 2 ≤ m) (i : CycleV m) : i∈cycleEdge i :=
  mem_cycleEdge.mpr ⟨(cycPrev_ne hm i).symm,(cycPrev_twice_ne hm i).symm⟩

theorem cycleEdge_other_mem {m : ℕ} (hm : 2 ≤ m) (i : CycleV m) :
    cycPrev (cycPrev i)∈cycleEdge (cycNext i) := by
  rw [mem_cycleEdge,cycPrev_next]
  exact ⟨cycPrev_twice_ne hm i,cycPrev_ne hm (cycPrev i)⟩

def cycleShadow {m : ℕ} (i v : CycleV m) : Finset (CycleV m) := (cycleEdge i).erase v

theorem mem_cycleShadow {m : ℕ} {i v x : CycleV m} :
    x∈cycleShadow i v ↔ x≠v ∧ x≠cycPrev i ∧ x≠cycPrev (cycPrev i) := by
  simp only [cycleShadow,mem_erase,mem_cycleEdge]

theorem consecutive_shadow_eq {m : ℕ} (i : CycleV m) :
    cycleShadow i i = cycleShadow (cycNext i) (cycPrev (cycPrev i)) := by
  ext x; simp only [mem_cycleShadow,cycPrev_next]; tauto

/-- Two differently indexed cycle edges can share a deleted-vertex face only
if their indices are consecutive, and the deleted vertices are the shared-face ranks. -/
theorem shadow_collision {m : ℕ} (hm : 2 ≤ m) {i j v w : CycleV m}
    (hv : v∈cycleEdge i) (hw : w∈cycleEdge j) (he : cycleShadow i v=cycleShadow j w) :
    (i=j ∧ v=w) ∨
    (j=cycNext i ∧ v=i ∧ w=cycPrev (cycPrev i)) ∨
    (i=cycNext j ∧ w=j ∧ v=cycPrev (cycPrev j)) := by
  have hforward (a b : CycleV m) (h : cycleShadow a b=cycleShadow (cycNext a) w) : b=a := by
    have H : a ∉ cycleShadow a b := by rw [h]; simp [mem_cycleShadow]
    by_contra hn
    exact H (mem_cycleShadow.mpr ⟨Ne.symm hn,(cycPrev_ne hm a).symm,(cycPrev_twice_ne hm a).symm⟩)
  have hcases : i=j ∨ j=cycNext i ∨ i=cycNext j := by
    have h1 : cycPrev j ∉ cycleShadow i v := by rw [he]; simp [mem_cycleShadow]
    have h2 : cycPrev (cycPrev j) ∉ cycleShadow i v := by rw [he]; simp [mem_cycleShadow]
    have h11 : cycPrev j=v ∨ cycPrev j=cycPrev i ∨ cycPrev j=cycPrev (cycPrev i) := by
      simpa only [mem_cycleShadow,not_and_or,not_not] using h1
    have h22 : cycPrev (cycPrev j)=v ∨ cycPrev (cycPrev j)=cycPrev i ∨ cycPrev (cycPrev j)=cycPrev (cycPrev i) := by
      simpa only [mem_cycleShadow,not_and_or,not_not] using h2
    rcases h11 with hb|hb|hb
    · rcases h22 with hc|hc|hc
      · exact ((cycPrev_ne hm (cycPrev j)) (hc.trans hb.symm)).elim
      · exact Or.inr (Or.inl (by
          have := cycPrev_injective hc
          simpa using congrArg cycNext this))
      · exact Or.inl (cycPrev_injective (cycPrev_injective hc)).symm
    · exact Or.inl (cycPrev_injective hb).symm
    · exact Or.inr (Or.inr (by
        have := cycPrev_injective hb
        simpa using (congrArg cycNext this).symm))
  rcases hcases with hij|hij|hij
  · subst j
    have : v=w := by
      by_contra hn
      have H : v ∈ cycleShadow i w := mem_erase.mpr ⟨hn,hv⟩
      rw [← he] at H
      exact (mem_erase.mp H).1 rfl
    exact Or.inl ⟨rfl,this⟩
  · subst j
    have hv' : v=i := hforward i v he
    have H : cycPrev (cycPrev i) ∉ cycleShadow (cycNext i) w := by rw [← he]; simp [mem_cycleShadow]
    have hw' : w=cycPrev (cycPrev i) := by
      by_contra hn
      exact H (mem_erase.mpr ⟨Ne.symm hn,cycleEdge_other_mem hm i⟩)
    exact Or.inr (Or.inl ⟨rfl,hv',hw'⟩)
  · subst i
    have H1 : j ∉ cycleShadow j w := by rw [← he]; simp [mem_cycleShadow]
    have hw' : w=j := by
      by_contra hn
      exact H1 (mem_erase.mpr ⟨Ne.symm hn,cycleEdge_current_mem hm j⟩)
    have H2 : cycPrev (cycPrev j) ∉ cycleShadow (cycNext j) v := by rw [he]; simp [mem_cycleShadow]
    have hv' : v=cycPrev (cycPrev j) := by
      by_contra hn
      exact H2 (mem_erase.mpr ⟨Ne.symm hn,cycleEdge_other_mem hm j⟩)
    exact Or.inr (Or.inr ⟨rfl,hw',hv'⟩)

/-- Rank order is represented by distinct integer ranks from 1 to 2m+1. -/
def RankOrder (m : ℕ) (P : ℕ→ℕ) : Prop :=
    (∀ i : CycleV m, 1≤P i.val ∧ P i.val≤2*m+1) ∧
    Function.Injective (fun i : CycleV m => P i.val)

/-- Zero-based rank of a deleted vertex in the given edge. -/
def rankCount {m : ℕ} (P : ℕ→ℕ) (e : Finset (CycleV m)) (v : CycleV m) : ℕ :=
    (e.filter (fun u => P u.val<P v.val)).card

theorem rankCount_lt {m : ℕ} (hm : 2 ≤ m) (P : ℕ→ℕ) (i v : CycleV m)
    (hv : v∈cycleEdge i) : rankCount P (cycleEdge i) v < CycleK m := by
  rw [←cycleEdge_card hm i]
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _,?_⟩
  intro he
  have H : v∈(cycleEdge i).filter (fun u=>P u.val<P v.val) := he.symm ▸ hv
  exact (Nat.lt_irrefl _) (mem_filter.mp H).2

def rankIdx {m : ℕ} (hm : 2 ≤ m) (P : ℕ→ℕ) (i v : CycleV m) (hv : v∈cycleEdge i) : Fin (CycleK m) :=
  ⟨rankCount P (cycleEdge i) v,rankCount_lt hm P i v hv⟩

/-- A single consistent coloring of actual shadow faces, with all ordered edge
tuples admissible. The rank order is an explicit total order on vertices. -/
def Admits {C : Type*} (m : ℕ) (hm : 2 ≤ m) (T : Finset (Fin (CycleK m)→C)) : Prop :=
  ∃ (P : ℕ→ℕ), RankOrder m P ∧ ∃ (φ : Finset (CycleV m)→C)
    (t : CycleV m → Fin (CycleK m)→C),
    (∀ i, t i∈T) ∧ ∀ i v (hv : v∈cycleEdge i), φ (cycleShadow i v)=t i (rankIdx hm P i v hv)

/-- Consistent tuples on consecutive edges induce an actual palette coloring. -/
theorem admits_of_consecutive {C : Type*} (m : ℕ) (hm : 2 ≤ m) (T : Finset (Fin (CycleK m)→C))
    (P : ℕ→ℕ) (hP : RankOrder m P) (t : CycleV m→Fin (CycleK m)→C) (ht : ∀ i,t i∈T)
    (hcon : ∀ i, t i (rankIdx hm P i i (cycleEdge_current_mem hm i)) =
                 t (cycNext i) (rankIdx hm P (cycNext i) (cycPrev (cycPrev i)) (cycleEdge_other_mem hm i))) :
    Admits m hm T := by
  classical
  have hcompat (i j v w : CycleV m) (hv : v∈cycleEdge i) (hw : w∈cycleEdge j)
      (he : cycleShadow i v=cycleShadow j w) : t i (rankIdx hm P i v hv)=t j (rankIdx hm P j w hw) := by
    rcases shadow_collision hm hv hw he with ⟨hij,hvw⟩|⟨hij,hvi,hwj⟩|⟨hij,hwj,hvi⟩
    · subst j; subst w; rfl
    · subst j; subst v; subst w; exact hcon i
    · subst i; subst w; subst v; exact (hcon j).symm
  let valid (S : Finset (CycleV m)) (c : C) : Prop :=
    ∃ (i v : CycleV m) (hv : v∈cycleEdge i), S=cycleShadow i v ∧ c=t i (rankIdx hm P i v hv)
  let defaultColor : C := t ⟨0,by omega⟩ ⟨0,by unfold CycleK; omega⟩
  let φ (S : Finset (CycleV m)) : C := if h : ∃ c, valid S c then Classical.choose h else defaultColor
  refine ⟨P,hP,φ,t,ht,?_⟩
  intro i v hv
  have hex : ∃ c, valid (cycleShadow i v) c := ⟨_,i,v,hv,rfl,rfl⟩
  have H : valid (cycleShadow i v) (φ (cycleShadow i v)) := by
    simp only [φ,dite_eq_left hex]
    exact Classical.choose_spec hex
  obtain ⟨j,w,hw,he,hc⟩ := H
  exact hc.trans (hcompat i j v w hv hw he).symm


end LSZTightCycles.ShortCycle
