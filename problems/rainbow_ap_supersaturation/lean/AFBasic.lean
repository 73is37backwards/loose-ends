module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic
@[expose] public section

namespace RainbowAmplification.AF
open Finset

abbrev Color := Fin 3

/-- Absence of a rainbow progression, with unordered endpoints allowed. -/
def RF (c : ℤ → Color) (l u : ℤ) : Prop :=
  ∀ x y z : ℤ, x ∈ Icc l u → y ∈ Icc l u → z ∈ Icc l u →
    x+z=2*y → c x=c y ∨ c x=c z ∨ c y=c z

def colPts (c : ℤ → Color) (l u : ℤ) (A : Color) : Finset ℤ :=
  (Icc l u).filter (fun x => c x=A)

def otherPts (c : ℤ → Color) (l u : ℤ) (A : Color) : Finset ℤ :=
  (Icc l u).filter (fun x => c x≠A)

def HasPair (c : ℤ → Color) (l u : ℤ) (A B : Color) : Prop :=
  ∃ x : ℤ, l≤x ∧ x+1≤u ∧
    ((c x=A ∧ c (x+1)=B) ∨ (c x=B ∧ c (x+1)=A))

def Triple (A B C : Color) : Prop := A≠B ∧ A≠C ∧ B≠C

theorem three_colors (A B C x : Color) (h : Triple A B C) :
    x=A ∨ x=B ∨ x=C := by
  unfold Triple at h
  revert h x C B A
  decide

theorem triple_swap (A B C : Color) (h : Triple A B C) : Triple A C B :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem triple_cycle (A B C : Color) (h : Triple A B C) : Triple B C A :=
  ⟨h.2.2,h.1.symm,h.2.1.symm⟩

theorem rf_mid {c : ℤ → Color} {l u x y z : ℤ} (h : RF c l u)
    (hx : x∈Icc l u) (hy : y∈Icc l u) (hz : z∈Icc l u)
    (he : x+z=2*y) (hne : c x≠c z) : c y=c x ∨ c y=c z := by
  rcases h x y z hx hy hz he with hxy | hxz | hyz
  · exact Or.inl hxy.symm
  · exact (hne hxz).elim
  · exact Or.inr hyz

theorem rf_last {c : ℤ → Color} {l u x y z : ℤ} (h : RF c l u)
    (hx : x∈Icc l u) (hy : y∈Icc l u) (hz : z∈Icc l u)
    (he : x+z=2*y) (hne : c x≠c y) : c z=c x ∨ c z=c y := by
  rcases h x y z hx hy hz he with hxy | hxz | hyz
  · exact (hne hxy).elim
  · exact Or.inl hxz.symm
  · exact Or.inr hyz.symm

theorem rf_restrict {c : ℤ → Color} {l u a b : ℤ} (h : RF c l u)
    (ha : l≤a) (hb : b≤u) : RF c a b := by
  intro x y z hx hy hz he
  exact h x y z (mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans hb⟩)
    (mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hy).1,(mem_Icc.mp hy).2.trans hb⟩)
    (mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hz).1,(mem_Icc.mp hz).2.trans hb⟩) he

theorem rf_affine {c : ℤ → Color} {l u a b : ℤ} (h : RF c l u) (s d : ℤ)
    (hf : ∀ i∈Icc a b, s+d*i∈Icc l u) :
    RF (fun i => c (s+d*i)) a b := by
  intro x y z hx hy hz he
  exact h _ _ _ (hf x hx) (hf y hy) (hf z hz) (by linear_combination d*he)

theorem rf_reverse {c : ℤ → Color} {l u : ℤ} (h : RF c l u) :
    RF (fun i => c (l+u-i)) l u := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using
    (rf_affine h (l+u) (-1) (a:=l) (b:=u) (fun i hi => by
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨by linarith,by linarith⟩))

theorem rf_shift {c : ℤ → Color} {l u : ℤ} (h : RF c l u) (s : ℤ) :
    RF (fun i => c (i+s)) (l-s) (u-s) := by
  simpa only [one_mul,add_comm] using rf_affine h s 1 (a:=l-s) (b:=u-s) (fun i hi => by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by linarith,by linarith⟩)

@[simp] theorem mem_colPts {c : ℤ→Color} {l u x : ℤ} {A : Color} :
    x∈colPts c l u A ↔ l≤x ∧ x≤u ∧ c x=A := by
  simp [colPts,mem_Icc,and_assoc]

@[simp] theorem mem_otherPts {c : ℤ→Color} {l u x : ℤ} {A : Color} :
    x∈otherPts c l u A ↔ l≤x ∧ x≤u ∧ c x≠A := by
  simp [otherPts,mem_Icc,and_assoc]

theorem colPts_shift_card (c : ℤ→Color) (l u s : ℤ) (A : Color) :
    (colPts (fun i=>c (i+s)) (l-s) (u-s) A).card=(colPts c l u A).card := by
  apply card_bij (fun i _ => i+s)
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hi
    exact mem_colPts.mpr ⟨by omega,by omega,h3⟩
  · intros; omega
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hi
    refine ⟨i-s,mem_colPts.mpr ⟨by omega,by omega,?_⟩,by omega⟩
    rwa [sub_add_cancel]

theorem colPts_reverse_card (c : ℤ→Color) (l u : ℤ) (A : Color) :
    (colPts (fun i=>c (l+u-i)) l u A).card=(colPts c l u A).card := by
  apply card_bij (fun i _ => l+u-i)
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hi
    exact mem_colPts.mpr ⟨by omega,by omega,h3⟩
  · intros; omega
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hi
    refine ⟨l+u-i,mem_colPts.mpr ⟨by omega,by omega,?_⟩,by omega⟩
    rwa [show l+u-(l+u-i)=i by omega]

theorem colPts_split (c : ℤ→Color) (l u k : ℤ) (A : Color)
    (hk : l≤k ∧ k≤u) :
    (colPts c l u A).card=(colPts c l k A).card+(colPts c (k+1) u A).card := by
  have he : colPts c l u A=colPts c l k A ∪ colPts c (k+1) u A := by
    ext x
    simp only [mem_union,mem_colPts]
    by_cases h : c x=A
    · simp [h]; omega
    · simp [h]
  have hd : Disjoint (colPts c l k A) (colPts c (k+1) u A) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨_,hx,_⟩ := mem_colPts.mp hx
    obtain ⟨hy,_,_⟩ := mem_colPts.mp hy
    omega
  rw [he,card_union_of_disjoint hd]

theorem otherPts_card (c : ℤ→Color) (l u : ℤ) (A B C : Color)
    (h : Triple A B C) :
    (otherPts c l u A).card=(colPts c l u B).card+(colPts c l u C).card := by
  have he : otherPts c l u A=colPts c l u B ∪ colPts c l u C := by
    ext x
    rcases three_colors A B C (c x) h with hx|hx|hx <;>
      simp [mem_otherPts,mem_colPts,hx,h.1,h.1.symm,h.2.1,h.2.1.symm,h.2.2,h.2.2.symm]
  have hd : Disjoint (colPts c l u B) (colPts c l u C) := by
    rw [disjoint_left]
    intro x hx hy
    exact h.2.2 ((mem_colPts.mp hx).2.2.symm.trans (mem_colPts.mp hy).2.2)
  rw [he,card_union_of_disjoint hd]

theorem colPts_subset_Icc (c : ℤ→Color) (l u : ℤ) (A : Color) :
    colPts c l u A ⊆ Icc l u := filter_subset _ _

theorem colPts_card_le_length (c : ℤ→Color) (l u : ℤ) (A : Color)
    (h : l≤u+1) : ((colPts c l u A).card:ℤ)≤u-l+1 := by
  have hh : ((colPts c l u A).card:ℤ)≤((Icc l u).card:ℤ) := by
    exact_mod_cast card_le_card (colPts_subset_Icc c l u A)
  rw [Int.card_Icc_of_le l u h] at hh
  omega

/-- A positive gap between all distinct ordered points bounds cardinality. -/
def Spaced (q : ℤ) (S : Finset ℤ) : Prop :=
  ∀ x∈S, ∀ y∈S, x<y → x+q≤y

theorem spaced_card (S : Finset ℤ) (q l u : ℤ) (_hq : 0<q) (hne : S.Nonempty)
    (hlo : ∀ x∈S,l≤x) (hhi : ∀ x∈S,x≤u) (hsp : Spaced q S) :
    q*((S.card:ℤ)-1)≤u-l := by
  induction S using Finset.induction_on_max generalizing u with
  | empty => simp at hne
  | insert a s hlt ih =>
    have ha := hlo a (mem_insert_self _ _)
    have hau := hhi a (mem_insert_self _ _)
    have hn : a∉s := fun h => (hlt a h).false
    rw [card_insert_of_notMem hn, Nat.cast_add,Nat.cast_one]
    by_cases hs : s.Nonempty
    · have hlow : ∀ x∈s,l≤x := fun x hx => hlo x (mem_insert_of_mem hx)
      have hhigh : ∀ x∈s,x≤a-q := fun x hx => by
        have hh := hsp x (mem_insert_of_mem hx) a (mem_insert_self _ _) (hlt x hx)
        omega
      have hspace : Spaced q s := fun x hx y hy => hsp x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
      have hh := ih (u:=a-q) hs hlow hhigh hspace
      nlinarith
    · have he : s=∅ := not_nonempty_iff_eq_empty.mp hs
      simp [he]
      omega

theorem spaced_card_interval (S : Finset ℤ) (q l u : ℤ) (hq : 0<q)
    (hl : l≤u+1) (hlo : ∀ x∈S,l≤x) (hhi : ∀ x∈S,x≤u) (hsp : Spaced q S) :
    q*(S.card:ℤ)≤u-l+q := by
  by_cases hn : S.Nonempty
  · have hh := spaced_card S q l u hq hn hlo hhi hsp
    nlinarith
  · simp [not_nonempty_iff_eq_empty.mp hn]
    omega

theorem no_pair_symm {c : ℤ→Color} {l u : ℤ} {A B : Color} :
    HasPair c l u A B ↔ HasPair c l u B A := by
  constructor <;> rintro ⟨x,h1,h2,h3⟩ <;> exact ⟨x,h1,h2,h3.symm⟩

theorem no_pair_restrict {c : ℤ→Color} {l u a b : ℤ} {A B : Color}
    (h : ¬ HasPair c l u A B) (ha : l≤a) (hb : b≤u) :
    ¬ HasPair c a b A B := by
  rintro ⟨x,h1,h2,h3⟩
  exact h ⟨x,ha.trans h1,h2.trans hb,h3⟩

theorem hasPair_reverse {c : ℤ→Color} {l u : ℤ} {A B : Color} :
    HasPair (fun i=>c (l+u-i)) l u A B ↔ HasPair c l u A B := by
  constructor
  · rintro ⟨x,h1,h2,h3⟩
    refine ⟨l+u-(x+1),by omega,by omega,?_⟩
    rw [show l+u-(x+1)+1=l+u-x by omega]
    tauto
  · rintro ⟨x,h1,h2,h3⟩
    refine ⟨l+u-(x+1),by omega,by omega,?_⟩
    dsimp only
    rw [show l+u-(l+u-(x+1))=x+1 by omega,
      show l+u-(l+u-(x+1)+1)=x by omega]
    tauto

theorem hasPair_shift {c : ℤ→Color} {l u s : ℤ} {A B : Color} :
    HasPair (fun i=>c (i+s)) (l-s) (u-s) A B ↔ HasPair c l u A B := by
  constructor
  · rintro ⟨x,h1,h2,h3⟩
    refine ⟨x+s,by omega,by omega,?_⟩
    rwa [show x+s+1=x+1+s by omega]
  · rintro ⟨x,h1,h2,h3⟩
    refine ⟨x-s,by omega,by omega,?_⟩
    dsimp only
    rw [show x-s+s=x by omega,show x-s+1+s=x+1 by omega]
    exact h3

end RainbowAmplification.AF
