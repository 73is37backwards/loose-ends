module
public import Mathlib
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- Count vertices in a fixed window along an absolute-rank list. -/
def fsListCount {α : Type*} (p : α → Bool) (L : List α) : ℕ := (L.filter p).length

@[simp] theorem fsListCount_nil {α : Type*} (p : α → Bool) : fsListCount p []=0 := rfl
@[simp] theorem fsListCount_append {α : Type*} (p : α → Bool) (L R : List α) :
    fsListCount p (L++R)=fsListCount p L+fsListCount p R := by simp [fsListCount]
@[simp] theorem fsListCount_cons {α : Type*} (p : α → Bool) (a : α) (L : List α) :
    fsListCount p (a::L)=fsListCount p L+(if p a then 1 else 0) := by
  by_cases h : p a <;> simp [fsListCount,h]
theorem fsListCount_le {α : Type*} (p : α → Bool) (L : List α) :
    fsListCount p L≤L.length := List.length_filter_le p L
@[simp] theorem fsListCount_reverse {α : Type*} (p : α → Bool) (L : List α) :
    fsListCount p L.reverse=fsListCount p L := by simp [fsListCount,List.filter_reverse]
theorem fsListCount_perm {α : Type*} (p : α → Bool) {L R : List α} (h : L.Perm R) :
    fsListCount p L=fsListCount p R := (h.filter p).length_eq

theorem fsListCount_take_mono {α : Type*} (p : α → Bool) (L : List α)
    {a b : ℕ} (h : a≤b) : fsListCount p (L.take a)≤fsListCount p (L.take b) := by
  exact ((List.take_sublist_take_left (l:=L) h).filter p).length_le

theorem fsListCount_take_exists {α : Type*} (p : α → Bool) (L : List α) (c : ℕ)
    (hc : c≤fsListCount p L) : ∃ t≤L.length,fsListCount p (L.take t)=c := by
  induction L generalizing c with
  | nil => simp at hc; exact ⟨0,by simp,by simp [hc]⟩
  | cons a L ih =>
    by_cases hz : c=0
    · exact ⟨0,by simp,by simp [hz]⟩
    by_cases hp : p a
    · have h' : c-1≤fsListCount p L := by
        rw [fsListCount_cons,ite_eq_left hp] at hc
        omega
      obtain ⟨t,ht,he⟩ := ih (c-1) h'
      refine ⟨t+1,by simpa using Nat.succ_le_succ ht,?_⟩
      simp only [List.take_succ_cons,fsListCount_cons,he,ite_eq_left hp]
      omega
    · have h' : c≤fsListCount p L := by simpa [fsListCount_cons,hp] using hc
      obtain ⟨t,ht,he⟩ := ih c h'
      refine ⟨t+1,by simpa using Nat.succ_le_succ ht,?_⟩
      simp only [List.take_succ_cons,fsListCount_cons,he,ite_eq_right hp,add_zero]

noncomputable def fsSmallCut {α : Type*} (p : α → Bool) (L : List α) (c : ℕ) : ℕ :=
  if h : ∃ t≤L.length,fsListCount p (L.take t)=c then Classical.choose h else 0

theorem fsSmallCut_spec {α : Type*} (p : α → Bool) (L : List α) (c : ℕ)
    (hc : c≤fsListCount p L) :
    fsSmallCut p L c≤L.length ∧ fsListCount p (L.take (fsSmallCut p L c))=c := by
  classical
  unfold fsSmallCut
  rw [dite_eq_left (fsListCount_take_exists p L c hc)]
  exact Classical.choose_spec (fsListCount_take_exists p L c hc)

theorem fsSmallCut_interior {α : Type*} (p : α → Bool) (L : List α) (c : ℕ)
    (hc : 0<c) (hc' : c<fsListCount p L) :
    0<fsSmallCut p L c ∧ fsSmallCut p L c<L.length := by
  obtain ⟨hle,he⟩ := fsSmallCut_spec p L c hc'.le
  constructor
  · by_contra! h
    have H : fsSmallCut p L c=0 := by omega
    rw [H,List.take_zero,fsListCount_nil] at he
    omega
  · by_contra! h
    have H : fsSmallCut p L c=L.length := by omega
    rw [H,List.take_length] at he
    omega

theorem fsSmallCut_inj {α : Type*} (p : α → Bool) (L : List α) {c c' : ℕ}
    (hc : c≤fsListCount p L) (hc' : c'≤fsListCount p L)
    (he : fsSmallCut p L c=fsSmallCut p L c') : c=c' := by
  have H := (fsSmallCut_spec p L c hc).2
  rw [he,(fsSmallCut_spec p L c' hc').2] at H
  exact H.symm

def fsCutPred (L : List ℕ) (t : ℕ) : ℕ := L[t-1]?.getD 0

theorem fsCutPred_mem {L : List ℕ} {t : ℕ} (ht : 0<t) (ht' : t≤L.length) :
    fsCutPred L t∈L := by
  unfold fsCutPred
  have h : t-1<L.length := by omega
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem fsCutPred_inj {L : List ℕ} (hn : L.Nodup) {t t' : ℕ}
    (ht : 0<t) (ht' : t≤L.length) (hu : 0<t') (hu' : t'≤L.length)
    (he : fsCutPred L t=fsCutPred L t') : t=t' := by
  unfold fsCutPred at he
  have h : t-1<L.length := by omega
  have h' : t'-1<L.length := by omega
  rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem h'] at he
  have H := List.Nodup.getElem_inj_iff hn (hi:=h) (hj:=h')
  have := H.mp he
  omega

theorem fsCutPred_target_inj (p : ℕ → Bool) (L : List ℕ) (hn : L.Nodup)
    {c c' : ℕ} (hc : 0<c) (hc' : c<fsListCount p L)
    (hd : 0<c') (hd' : c'<fsListCount p L)
    (he : fsCutPred L (fsSmallCut p L c)=fsCutPred L (fsSmallCut p L c')) : c=c' := by
  have H := fsSmallCut_interior p L c hc hc'
  have H' := fsSmallCut_interior p L c' hd hd'
  exact fsSmallCut_inj p L hc'.le hd'.le
    (fsCutPred_inj hn H.1 H.2.le H'.1 H'.2.le he)

/-- Insert two blocks into an ordered list at two different prefix lengths. -/
def fsInsertTwo {α : Type*} (F X Y : List α) (s t : ℕ) :=
  if s≤t then F.take s++X++(F.drop s).take (t-s)++Y++F.drop t
  else F.take t++Y++(F.drop t).take (s-t)++X++F.drop s

theorem fsTakeSplit {α : Type*} (F : List α) {s t : ℕ} (h : s≤t) :
    F.take s++(F.drop s).take (t-s)=F.take t := by
  rw [←List.take_append_drop s (F.take t)]
  congr 1
  · rw [List.take_take,min_eq_left h]
  · rw [List.drop_take]


theorem fsInsertTwo_perm {α : Type*} (F X Y : List α) (s t : ℕ) :
    (fsInsertTwo F X Y s t).Perm (F++X++Y) := by
  unfold fsInsertTwo
  split_ifs with h
  · let A := F.take s
    let B := (F.drop s).take (t-s)
    let C := F.drop t
    have H1 : (A++X++B++Y++C).Perm (A++B++X++Y++C) := by
      simpa only [List.append_assoc] using
        ((List.perm_append_comm (l₁:=X) (l₂:=B)).append_left A).append_right (Y++C)
    have H2 : (A++B++X++Y++C).Perm (A++B++C++X++Y) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁:=X++Y) (l₂:=C)).append_left (A++B)
    have H3 : A++B++C=F := by
      unfold A B C
      rw [fsTakeSplit F h,List.take_append_drop]
    exact (H1.trans H2).trans (by rw [H3])
  · have h' : t ≤ s := by omega
    let A := F.take t
    let B := (F.drop t).take (s-t)
    let C := F.drop s
    have H1 : (A++Y++B++X++C).Perm (A++B++Y++X++C) := by
      simpa only [List.append_assoc] using
        ((List.perm_append_comm (l₁:=Y) (l₂:=B)).append_left A).append_right (X++C)
    have H2 : (A++B++Y++X++C).Perm (A++B++C++Y++X) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁:=Y++X) (l₂:=C)).append_left (A++B)
    have H3 : A++B++C=F := by
      unfold A B C
      rw [fsTakeSplit F h',List.take_append_drop]
    have H4 : (A++B++C++Y++X).Perm (F++X++Y) := by
      rw [H3]
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁:=Y) (l₂:=X)).append_left F
    exact (H1.trans H2).trans H4

end LSZTightCycles.GeneralCycle
