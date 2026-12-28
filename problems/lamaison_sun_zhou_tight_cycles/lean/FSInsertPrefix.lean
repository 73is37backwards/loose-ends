module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallList
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSRankList
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- A list segment indexed by its two endpoint cut lengths. -/
def fsInsertSeg {α : Type*} (F : List α) (a b : ℕ) : List α :=
  (F.drop a).take (b-a)

@[simp] theorem fsInsertSeg_zero {α : Type*} (F : List α) (b : ℕ) :
    fsInsertSeg F 0 b=F.take b := by simp [fsInsertSeg]

@[simp] theorem fsInsertSeg_tail {α : Type*} (F : List α) (a : ℕ) :
    fsInsertSeg F a F.length=F.drop a := by
  unfold fsInsertSeg
  rw [←List.length_drop,List.take_length]

theorem fsInsertSeg_append {α : Type*} (F : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    fsInsertSeg F a b++fsInsertSeg F b c=fsInsertSeg F a c := by
  have H := fsTakeSplit (F.drop a) (s:=b-a) (t:=c-a) (by omega)
  rw [List.drop_drop] at H
  have h1 : a+(b-a)=b := by omega
  have h2 : c-a-(b-a)=c-b := by omega
  rw [h1,h2] at H
  exact H

theorem fsInsertSeg_single {α : Type*} (F : List α) (q : ℕ) (hq : q < F.length) :
    fsInsertSeg F q (q+1)=[F[q]] := by
  unfold fsInsertSeg
  rw [show q+1-q=1 by omega,List.drop_eq_getElem_cons hq]
  rfl

theorem fsInsertSeg_split {α : Type*} (F : List α) {a b q : ℕ}
    (haq : a ≤ q) (hqb : q < b) (hq : q < F.length) :
    fsInsertSeg F a b=fsInsertSeg F a q++F[q]::fsInsertSeg F (q+1) b := by
  rw [←fsInsertSeg_append F (a:=a) (b:=q+1) (c:=b) (by omega) (by omega),
    ←fsInsertSeg_append F (a:=a) (b:=q) (c:=q+1) haq (by omega),fsInsertSeg_single F q hq]
  simp [List.append_assoc]

theorem fsTakeSeg_count {α : Type*} (p : α→Bool) (F : List α) {a b : ℕ} (hab : a ≤ b) :
    fsListCount p (F.take a)+fsListCount p (fsInsertSeg F a b)=fsListCount p (F.take b) := by
  rw [←fsListCount_append,←fsInsertSeg_zero,fsInsertSeg_append F (by omega : 0 ≤ a) hab,fsInsertSeg_zero]

theorem fsInsertTwo_sorted {α : Type*} (F X Y : List α) {s t : ℕ} (h : s ≤ t) :
    fsInsertTwo F X Y s t=
      fsInsertSeg F 0 s++X++fsInsertSeg F s t++Y++fsInsertSeg F t F.length := by
  unfold fsInsertTwo
  rw [ite_eq_left h,fsInsertSeg_zero,fsInsertSeg_tail]
  rfl

theorem fsInsertTwo_swap {α : Type*} (F X Y : List α) {s t : ℕ} (h : t < s) :
    fsInsertTwo F X Y s t=fsInsertTwo F Y X t s := by
  unfold fsInsertTwo
  rw [ite_eq_right (by omega : ¬ s ≤ t),ite_eq_left h.le]

theorem fsInsertTwo_filler_prefix_sorted {α : Type*} (F X Y : List α) {s t q : ℕ}
    (hst : s ≤ t) (_ht : t ≤ F.length) (hq : q < F.length) (p : α→Bool) :
    ∃ A B,fsInsertTwo F X Y s t=A++F[q]::B ∧
      fsListCount p A=fsListCount p (F.take q)+
        (if s ≤ q then fsListCount p X else 0)+(if t ≤ q then fsListCount p Y else 0) := by
  by_cases h1 : q < s
  · refine ⟨fsInsertSeg F 0 q,fsInsertSeg F (q+1) s++X++fsInsertSeg F s t++Y++fsInsertSeg F t F.length,?_,?_⟩
    · rw [fsInsertTwo_sorted F X Y hst,fsInsertSeg_split F (by omega : 0 ≤ q) h1 hq]
      simp [List.append_assoc]
    · rw [fsInsertSeg_zero,ite_eq_right (by omega : ¬ s ≤ q),ite_eq_right (by omega : ¬ t ≤ q)]
      omega
  by_cases h2 : q < t
  · refine ⟨fsInsertSeg F 0 s++X++fsInsertSeg F s q,
      fsInsertSeg F (q+1) t++Y++fsInsertSeg F t F.length,?_,?_⟩
    · rw [fsInsertTwo_sorted F X Y hst,fsInsertSeg_split F (by omega : s ≤ q) h2 hq]
      simp [List.append_assoc]
    · have H := fsTakeSeg_count p F (by omega : s ≤ q)
      simp only [fsListCount_append,fsInsertSeg_zero,ite_eq_left (by omega : s ≤ q),ite_eq_right (by omega : ¬ t ≤ q),add_zero]
      omega
  · refine ⟨fsInsertSeg F 0 s++X++fsInsertSeg F s t++Y++fsInsertSeg F t q,
      fsInsertSeg F (q+1) F.length,?_,?_⟩
    · rw [fsInsertTwo_sorted F X Y hst,fsInsertSeg_split F (by omega : t ≤ q) hq hq]
      simp [List.append_assoc]
    · have H1 := fsTakeSeg_count p F hst
      have H2 := fsTakeSeg_count p F (by omega : t ≤ q)
      simp only [fsListCount_append,fsInsertSeg_zero,ite_eq_left (by omega : s ≤ q),ite_eq_left (by omega : t ≤ q)]
      omega

/-- Exact prefix of a filler vertex, after inserting two arbitrary blocks.
The result includes a concrete list split, not merely a cardinal identity. -/
theorem fsInsertTwo_filler_prefix {α : Type*} (F X Y : List α) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < F.length) (p : α→Bool) :
    ∃ A B,fsInsertTwo F X Y s t=A++F[q]::B ∧
      fsListCount p A=fsListCount p (F.take q)+
        (if s ≤ q then fsListCount p X else 0)+(if t ≤ q then fsListCount p Y else 0) := by
  by_cases hst : s ≤ t
  · exact fsInsertTwo_filler_prefix_sorted F X Y hst ht hq p
  · have H := fsInsertTwo_filler_prefix_sorted F Y X (by omega : t ≤ s) hs hq p
    obtain ⟨A,B,hAB,hcount⟩ := H
    exact ⟨A,B,(fsInsertTwo_swap F X Y (by omega)).trans hAB,by omega⟩

/-- Prefix of a vertex in the first inserted block. At equal cuts, the first
block precedes the second. -/
theorem fsInsertTwo_X_prefix {α : Type*} (F X Y : List α) (s t q : ℕ)
    (_hs : s ≤ F.length) (_ht : t ≤ F.length) (hq : q < X.length) (p : α→Bool) :
    ∃ A B,fsInsertTwo F X Y s t=A++X[q]::B ∧
      fsListCount p A=fsListCount p (F.take s)+fsListCount p (X.take q)+
        (if t < s then fsListCount p Y else 0) := by
  have hX : X=X.take q++X[q]::X.drop (q+1) := by
    conv_lhs => rw [←List.take_append_drop q X,List.drop_eq_getElem_cons hq]
  by_cases h : s ≤ t
  · refine ⟨F.take s++X.take q,X.drop (q+1)++fsInsertSeg F s t++Y++fsInsertSeg F t F.length,?_,?_⟩
    · rw [fsInsertTwo_sorted F X Y h,fsInsertSeg_zero]
      conv_lhs => rw [hX]
      simp only [List.append_assoc,List.cons_append]
    · simp [show ¬ t < s by omega]
  · have h' : t < s := by omega
    refine ⟨F.take t++Y++fsInsertSeg F t s++X.take q,X.drop (q+1)++fsInsertSeg F s F.length,?_,?_⟩
    · rw [fsInsertTwo_swap F X Y h',fsInsertTwo_sorted F Y X h'.le,fsInsertSeg_zero]
      conv_lhs => rw [hX]
      simp only [List.append_assoc,List.cons_append]
    · have H := fsTakeSeg_count p F h'.le
      simp only [fsListCount_append,ite_eq_left h']
      omega

/-- Prefix of a vertex in the second inserted block, including the first
block precisely when its cutoff is at most the second cutoff. -/
theorem fsInsertTwo_Y_prefix {α : Type*} (F X Y : List α) (s t q : ℕ)
    (_hs : s ≤ F.length) (_ht : t ≤ F.length) (hq : q < Y.length) (p : α→Bool) :
    ∃ A B,fsInsertTwo F X Y s t=A++Y[q]::B ∧
      fsListCount p A=fsListCount p (F.take t)+fsListCount p (Y.take q)+
        (if s ≤ t then fsListCount p X else 0) := by
  have hY : Y=Y.take q++Y[q]::Y.drop (q+1) := by
    conv_lhs => rw [←List.take_append_drop q Y,List.drop_eq_getElem_cons hq]
  by_cases h : s ≤ t
  · refine ⟨F.take s++X++fsInsertSeg F s t++Y.take q,Y.drop (q+1)++fsInsertSeg F t F.length,?_,?_⟩
    · rw [fsInsertTwo_sorted F X Y h,fsInsertSeg_zero]
      conv_lhs => rw [hY]
      simp only [List.append_assoc,List.cons_append]
    · have H := fsTakeSeg_count p F h
      simp only [fsListCount_append,ite_eq_left h]
      omega
  · have h' : t < s := by omega
    refine ⟨F.take t++Y.take q,Y.drop (q+1)++fsInsertSeg F t s++X++fsInsertSeg F s F.length,?_,?_⟩
    · rw [fsInsertTwo_swap F X Y h',fsInsertTwo_sorted F Y X h'.le,fsInsertSeg_zero]
      conv_lhs => rw [hY]
      simp only [List.append_assoc,List.cons_append]
    · simp [h]

theorem fsIdxOf_split {α : Type*} [DecidableEq α] {A B : List α} {v : α}
    (hnd : (A++v::B).Nodup) : (A++v::B).idxOf v=A.length := by
  have hv : v ∉ A := by
    intro H
    exact (List.nodup_append.mp hnd).2.2 _ H _ (by simp) rfl
  simp [List.idxOf_append_of_notMem hv]

/-- Exact absolute index after insertion, with arbitrary unchanged outer blocks. -/
theorem fsInsertTwo_filler_idx {α : Type*} [DecidableEq α] (B0 F X Y H0 : List α) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < F.length)
    (hnd : (B0++F++X++Y++H0).Nodup) :
    (B0++fsInsertTwo F X Y s t++H0).idxOf F[q]=
      B0.length+q+(if s ≤ q then X.length else 0)+(if t ≤ q then Y.length else 0) := by
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_filler_prefix F X Y s t q hs ht hq (fun _=>true)
  have hn : (B0++fsInsertTwo F X Y s t++H0).Nodup := by
    have H := ((fsInsertTwo_perm F X Y s t).append_left B0).append_right H0
    exact H.nodup_iff.mpr (by simpa [List.append_assoc] using hnd)
  have hE : B0++fsInsertTwo F X Y s t++H0=(B0++A)++F[q]::(B++H0) := by
    rw [hAB]; simp [List.append_assoc]
  rw [hE,fsIdxOf_split (hE ▸ hn)]
  simp only [fsListCount,List.filter_true,List.length_take,min_eq_left hq.le] at hc
  simp only [List.length_append]
  omega

theorem fsInsertTwo_filler_adjacent {α : Type*} [DecidableEq α] (B0 F X Y H0 : List α) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q+1 < F.length)
    (hnd : (B0++F++X++Y++H0).Nodup) (hsq : s ≠ q+1) (htq : t ≠ q+1) :
    (B0++fsInsertTwo F X Y s t++H0).idxOf (F[q]'(by omega))+1=
      (B0++fsInsertTwo F X Y s t++H0).idxOf F[q+1] := by
  rw [fsInsertTwo_filler_idx B0 F X Y H0 s t q hs ht (by omega) hnd,
    fsInsertTwo_filler_idx B0 F X Y H0 s t (q+1) hs ht hq hnd]
  split_ifs <;> omega

/-- Exact filler prefix in the full order with fixed lower/upper blocks. -/
theorem fsInsertTwo_filler_outer_prefix {α : Type*} (B0 F X Y H0 : List α) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < F.length) (p : α→Bool) :
    ∃ A B,B0++fsInsertTwo F X Y s t++H0=A++F[q]::B ∧
      fsListCount p A=fsListCount p B0+fsListCount p (F.take q)+
        (if s ≤ q then fsListCount p X else 0)+(if t ≤ q then fsListCount p Y else 0) := by
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_filler_prefix F X Y s t q hs ht hq p
  refine ⟨B0++A,B++H0,?_,?_⟩
  · rw [hAB]; simp [List.append_assoc]
  · rw [fsListCount_append,hc]
    omega

/-- Exact first-block prefix in the full order, including the fixed lower block. -/
theorem fsInsertTwo_X_outer_prefix {α : Type*} (B0 F X Y H0 : List α) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < X.length) (p : α→Bool) :
    ∃ A B,B0++fsInsertTwo F X Y s t++H0=A++X[q]::B ∧
      fsListCount p A=fsListCount p B0+fsListCount p (F.take s)+fsListCount p (X.take q)+
        (if t < s then fsListCount p Y else 0) := by
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_X_prefix F X Y s t q hs ht hq p
  refine ⟨B0++A,B++H0,?_,?_⟩
  · rw [hAB]; simp [List.append_assoc]
  · rw [fsListCount_append,hc]
    omega

/-- Exact second-block prefix in the full order, including the fixed lower block. -/
theorem fsInsertTwo_Y_outer_prefix {α : Type*} (B0 F X Y H0 : List α) (s t q : ℕ)
    (hs : s ≤ F.length) (ht : t ≤ F.length) (hq : q < Y.length) (p : α→Bool) :
    ∃ A B,B0++fsInsertTwo F X Y s t++H0=A++Y[q]::B ∧
      fsListCount p A=fsListCount p B0+fsListCount p (F.take t)+fsListCount p (Y.take q)+
        (if s ≤ t then fsListCount p X else 0) := by
  obtain ⟨A,B,hAB,hc⟩ := fsInsertTwo_Y_prefix F X Y s t q hs ht hq p
  refine ⟨B0++A,B++H0,?_,?_⟩
  · rw [hAB]; simp [List.append_assoc]
  · rw [fsListCount_append,hc]
    omega


end LSZTightCycles.GeneralCycle
