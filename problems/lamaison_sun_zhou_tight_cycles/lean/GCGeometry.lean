module
public import Mathlib
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

def step {n : ℕ} (i : Fin n) (a : ℕ) : Fin n :=
  ⟨(i.val+a)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def next {n : ℕ} (i : Fin n) : Fin n := step i 1

def incoming {n : ℕ} (k : ℕ) (i : Fin n) : Fin n := step i k

def dist {n : ℕ} (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then j.val-i.val else n-i.val+j.val

theorem dist_lt {n : ℕ} (i j : Fin n) : dist i j<n := by
  have := i.isLt
  have := j.isLt
  unfold dist
  split <;> omega

theorem step_val {n : ℕ} (i : Fin n) {a : ℕ} (ha : a<n) :
    (step i a).val = if i.val+a<n then i.val+a else i.val+a-n := by
  have hi := i.isLt
  change (i.val+a)%n=_
  by_cases h : i.val+a<n
  · simp [h,Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega : n ≤ i.val+a),Nat.mod_eq_of_lt (by omega)]

theorem step_dist {n : ℕ} (i j : Fin n) : step i (dist i j)=j := by
  apply Fin.ext
  rw [step_val i (dist_lt i j)]
  have hi := i.isLt
  have hj := j.isLt
  unfold dist
  split_ifs <;> omega

theorem dist_step_step {n : ℕ} (i : Fin n) {a b : ℕ} (ha : a<n) (hb : b<n) :
    dist (step i a) (step i b) = if a≤b then b-a else n-a+b := by
  have hi := i.isLt
  unfold dist
  rw [step_val i ha,step_val i hb]
  split_ifs <;> omega

theorem step_zero {n : ℕ} (i : Fin n) : step i 0=i := by
  apply Fin.ext
  change (i.val+0)%n=i.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt i.isLt

theorem dist_step {n : ℕ} (i : Fin n) {a : ℕ} (ha : a<n) : dist i (step i a)=a := by
  simpa [step_zero] using dist_step_step i (a:=0) (by have := i.isLt; omega) ha

theorem step_inj {n : ℕ} (i : Fin n) {a b : ℕ} (ha : a<n) (hb : b<n) (h : step i a=step i b) : a=b := by
  have H := congrArg (dist i) h
  rw [dist_step i ha,dist_step i hb] at H
  exact H

def edge {n : ℕ} (k : ℕ) (i : Fin n) : Finset (Fin n) :=
  (univ : Finset (Fin k)).image (fun a=>step i a.val)

theorem mem_edge {n k : ℕ} (hn : k≤n) (i x : Fin n) :
    x∈edge k i ↔ dist i x<k := by
  unfold edge
  constructor
  · intro hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rw [dist_step i (by have := a.isLt; omega)]
    exact a.isLt
  · intro hx
    exact mem_image.mpr ⟨⟨dist i x,hx⟩,mem_univ _,step_dist i x⟩

theorem edge_card {n k : ℕ} (hn : k≤n) (i : Fin n) : (edge k i).card=k := by
  unfold edge
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b h
  apply Fin.ext
  exact step_inj i (by have := a.isLt; omega) (by have := b.isLt; omega) h

theorem current_mem {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (i : Fin n) : i∈edge k i := by
  rw [mem_edge (by omega)]
  have H := dist_step i (a:=0) (by omega)
  rw [step_zero] at H
  omega

theorem incoming_mem {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (i : Fin n) :
    incoming k i∈edge k (next i) := by
  rw [mem_edge (by omega)]
  unfold incoming next
  rw [dist_step_step i (by omega) (by omega),ite_eq_left (by omega : 1≤k)]
  omega

theorem current_not_next {n k : ℕ} (hn : k+2≤n) (i : Fin n) :
    i∉edge k (next i) := by
  rw [mem_edge (by omega)]
  unfold next
  have h := dist_step_step i (a:=1) (b:=0) (by omega) (by omega)
  rw [step_zero] at h
  simp at h
  omega

theorem incoming_not_current {n k : ℕ} (hn : k+2≤n) (i : Fin n) :
    incoming k i∉edge k i := by
  rw [mem_edge (by omega)]
  unfold incoming
  rw [dist_step i (by omega)]
  omega

def shadow {n : ℕ} (k : ℕ) (i v : Fin n) : Finset (Fin n) := (edge k i).erase v

theorem consecutive_shadow_eq {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (i : Fin n) :
    shadow k i i = shadow k (next i) (incoming k i) := by
  apply Finset.ext
  intro x
  let a := dist i x
  have ha : a<n := dist_lt i x
  have hx : step i a=x := step_dist i x
  have hdist : dist (next i) x=if 1≤a then a-1 else n-1+a := by
    rw [←hx]
    exact dist_step_step i (by omega) ha
  have hxi : x=i ↔ a=0 := by
    constructor
    · intro h; rw [h] at hx
      exact step_inj i ha (by omega) (hx.trans (step_zero i).symm)
    · intro h; rw [h,step_zero] at hx; exact hx.symm
  have hxk : x=incoming k i ↔ a=k := by
    constructor
    · intro h; rw [h] at hx
      exact step_inj i ha (by omega) hx
    · intro h; rw [h] at hx; exact hx.symm
  simp only [shadow,mem_erase,mem_edge (by omega : k≤n),hdist]
  change (¬ x=i ∧ a<k) ↔ (¬ x=incoming k i ∧ (if 1≤a then a-1 else n-1+a)<k)
  rw [hxi,hxk]
  split_ifs <;> omega

/-- Two nonconsecutive starts lose at least two different vertices from the first window. -/
theorem two_missing {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (i j : Fin n)
    (hd : 2≤dist i j) (hd' : dist i j+2≤n) :
    ∃ x y : Fin n, x≠y ∧ x∈edge k i ∧ y∈edge k i ∧ x∉edge k j ∧ y∉edge k j := by
  let d := dist i j
  let a := d+k-n
  have hj : step i d=j := step_dist i j
  have hd0 : d<n := dist_lt i j
  have ha : a+1<k := by dsimp [a,d]; omega
  have had : a+1<d := by dsimp [a,d]; omega
  have han : a+1<n := by omega
  have hl : k≤n-d+a := by dsimp [a]; omega
  refine ⟨step i a,step i (a+1),?_,?_,?_,?_,?_⟩
  · intro he
    have := step_inj i (a:=a) (b:=a+1) (by omega) han he
    omega
  · rw [mem_edge (by omega),dist_step i (by omega)]; omega
  · rw [mem_edge (by omega),dist_step i han]; omega
  · rw [mem_edge (by omega),←hj,dist_step_step i hd0 (by omega),ite_eq_right (by omega : ¬d≤a)]
    omega
  · rw [mem_edge (by omega),←hj,dist_step_step i hd0 han,ite_eq_right (by omega : ¬d≤a+1)]
    omega

theorem shadow_collision {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) {i j v w : Fin n}
    (hv : v∈edge k i) (hw : w∈edge k j) (he : shadow k i v=shadow k j w) :
    (i=j ∧ v=w) ∨ (j=next i ∧ v=i ∧ w=incoming k i) ∨
    (i=next j ∧ w=j ∧ v=incoming k j) := by
  have hcases : i=j ∨ j=next i ∨ i=next j := by
    let d := dist i j
    have hd : d<n := dist_lt i j
    have hj : step i d=j := step_dist i j
    by_cases h0 : d=0
    · rw [h0,step_zero] at hj; exact Or.inl hj
    by_cases h1 : d=1
    · rw [h1] at hj; exact Or.inr (Or.inl hj.symm)
    by_cases h2 : d+1=n
    · have hdist : dist j i=1 := by
        have H := dist_step_step i (a:=d) (b:=0) hd (by omega)
        rw [hj,step_zero,ite_eq_right (by omega : ¬d≤0)] at H
        omega
      exact Or.inr (Or.inr (by simpa only [next,hdist] using (step_dist j i).symm))
    · obtain ⟨x,y,hxy,hxi,hyi,hxj,hyj⟩ := two_missing hk hn i j (by change 2≤d; omega) (by change d+2≤n; omega)
      have hxv : x=v := by
        by_contra h
        have hmem : x∈shadow k j w := he ▸ mem_erase.mpr ⟨h,hxi⟩
        exact hxj (mem_erase.mp hmem).2
      have hyv : y=v := by
        by_contra h
        have hmem : y∈shadow k j w := he ▸ mem_erase.mpr ⟨h,hyi⟩
        exact hyj (mem_erase.mp hmem).2
      exact (hxy (hxv.trans hyv.symm)).elim
  have forward (a b c : Fin n) (hb : b∈edge k a) (hc : c∈edge k (next a))
      (h : shadow k a b=shadow k (next a) c) : b=a ∧ c=incoming k a := by
    have hb' : b=a := by
      by_contra hh
      have hmem : a∈shadow k (next a) c := h ▸ mem_erase.mpr ⟨Ne.symm hh,current_mem hk hn a⟩
      exact current_not_next hn a (mem_erase.mp hmem).2
    have hc' : c=incoming k a := by
      by_contra hh
      have hmem : incoming k a∈shadow k a b := h.symm ▸ mem_erase.mpr ⟨Ne.symm hh,incoming_mem hk hn a⟩
      exact incoming_not_current hn a (mem_erase.mp hmem).2
    exact ⟨hb',hc'⟩
  rcases hcases with h | h | h
  · subst j
    have : v=w := by
      by_contra hh
      have hmem : v∈shadow k i v := he.symm ▸ mem_erase.mpr ⟨hh,hv⟩
      exact (mem_erase.mp hmem).1 rfl
    exact Or.inl ⟨rfl,this⟩
  · subst j
    obtain ⟨hv',hw'⟩ := forward i v w hv hw he
    exact Or.inr (Or.inl ⟨rfl,hv',hw'⟩)
  · subst i
    obtain ⟨hw',hv'⟩ := forward j w v hw hv he.symm
    exact Or.inr (Or.inr ⟨rfl,hw',hv'⟩)


end LSZTightCycles.GeneralCycle
