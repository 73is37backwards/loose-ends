module
public import problems.rainbow_ap_supersaturation.lean.AFAdjacent
@[expose] public section

namespace RainbowAmplification.AF
open Finset

/-- All three unordered unlike adjacencies occur. -/
private def AllAdj (c : ℤ → Color) (l u : ℤ) : Prop :=
  ∀ X Y : Color, X ≠ Y → HasPair c l u X Y

private theorem all_of_three {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hAB : HasPair c l u A B) (hBC : HasPair c l u B C)
    (hCA : HasPair c l u C A) : AllAdj c l u := by
  intro X Y hXY
  rcases three_colors A B C X h with hX|hX|hX <;>
    rcases three_colors A B C Y h with hY|hY|hY <;> subst X <;> subst Y
  all_goals first | exact (hXY rfl).elim | exact hAB | exact hBC | exact hCA |
    exact no_pair_symm.mp hAB | exact no_pair_symm.mp hBC | exact no_pair_symm.mp hCA

private theorem third_color (A B : Color) (h : A ≠ B) : ∃ C, Triple A B C := by
  unfold Triple
  revert h B A
  decide

private theorem all_length {c : ℤ→Color} {l u : ℤ} (h : AllAdj c l u) : l+1≤ u := by
  obtain ⟨i,hi,hu,_⟩ := h 0 1 (by decide)
  omega

private theorem first_color {c : ℤ→Color} {l u : ℤ} {A : Color}
    (hne : (colPts c l u A).Nonempty) : ∃ k : ℤ,
      l≤ k ∧ k≤ u ∧ c k=A ∧ ∀ i, l≤ i → i< k → c i≠A := by
  let S := colPts c l u A
  let k := S.min' hne
  have hk := mem_colPts.mp (Finset.min'_mem S hne)
  refine ⟨k,hk.1,hk.2.1,hk.2.2,?_⟩
  intro i hi hik hc
  have him : i∈S := mem_colPts.mpr ⟨hi,le_trans hik.le hk.2.1,hc⟩
  exact (not_le_of_gt hik) (Finset.min'_le S i him)

private theorem pair_trim_first {c : ℤ→Color} {N : ℤ} {X Y : Color}
    (h : HasPair c 1 N X Y)
    (hn : ¬ ((c 1=X ∧ c 2=Y) ∨ (c 1=Y ∧ c 2=X))) : HasPair c 2 N X Y := by
  obtain ⟨i,hi,hu,hp⟩ := h
  have h2 : 2≤ i := by
    by_contra ht
    have he : i=1 := by omega
    subst i
    exact hn hp
  exact ⟨i,h2,hu,hp⟩

private theorem hasPair_reflect {c : ℤ→Color} {l u s : ℤ} {X Y : Color} :
    HasPair (fun i => c (s-i)) l u X Y ↔ HasPair c (s-u) (s-l) X Y := by
  constructor
  · rintro ⟨i,hi,hu,hp⟩
    refine ⟨s-i-1,by omega,by omega,?_⟩
    dsimp only at hp
    rw [show s-i-1=s-(i+1) by ring,show s-(i+1)+1=s-i by ring]
    tauto
  · rintro ⟨i,hi,hu,hp⟩
    refine ⟨s-i-1,by omega,by omega,?_⟩
    dsimp only
    rw [show s-(s-i-1)=i+1 by ring,show s-(s-i-1+1)=i by ring]
    tauto

private theorem rf_reflect {c : ℤ→Color} {a b s : ℤ} (hr : RF c a b) :
    RF (fun i=> c (s-i)) (s-b) (s-a) := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using
    (rf_affine hr s (-1) (a:=s-b) (b:=s-a) (fun i hi=> by
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨by linarith,by linarith⟩))

private def Shortest (c : ℤ→Color) (a b N : ℤ) : Prop :=
  ∀ x y, a≤ x → y≤ b → AllAdj c x y → N-1≤ y-x

private structure EndWord (c : ℤ→Color) (N : ℤ) (A B C : Color) : Prop where
  colors : Triple A B C
  len : 3≤ N
  first : c 1=A
  second : c 2=B
  beforeLast : c (N-1)=C
  last : c N=A
  inner : ∀ i, 1< i → i< N → c i≠A

/-- A shortest interval containing all unlike adjacencies has the shape A B ... C A,
with no A in its interior. -/
private theorem shortest_shape (c : ℤ→Color) (a b N : ℤ) (ha : a≤1) (hb : N≤ b)
    (hW : AllAdj c 1 N) (hm : Shortest c a b N) : ∃ A B C, EndWord c N A B C := by
  have hN := all_length hW
  have hAB : c 1≠c 2 := by
    intro he
    have ht : AllAdj c 2 N := by
      intro X Y hXY
      apply pair_trim_first (hW X Y hXY)
      rintro (⟨hx,hy⟩|⟨hy,hx⟩)
      · exact hXY (hx.symm.trans (he.trans hy))
      · exact hXY (hx.symm.trans (he.symm.trans hy))
    have hh := hm 2 N (by omega) hb ht
    omega
  let A := c 1
  let B := c 2
  obtain ⟨C,hABC⟩ := third_color A B hAB
  have h1 : c 1=A := rfl
  have h2 : c 2=B := rfl
  have hBC : HasPair c 2 N B C := by
    apply pair_trim_first (hW B C hABC.2.2)
    rw [h1,h2]
    rintro (⟨h,_⟩|⟨h,_⟩)
    · exact hABC.1 h
    · exact hABC.2.1 h
  have hCA : HasPair c 2 N C A := by
    apply pair_trim_first (hW C A hABC.2.1.symm)
    rw [h1,h2]
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact hABC.1 h.symm
    · exact hABC.2.2 h
  have hnAB : ¬ HasPair c 2 N A B := by
    intro h
    have hh := hm 2 N (by omega) hb (all_of_three hABC h hBC hCA)
    omega
  have hAne : (colPts c 2 N A).Nonempty := by
    obtain ⟨i,hi,hu,hp⟩ := hCA
    rcases hp with ⟨_,h⟩|⟨h,_⟩
    · exact ⟨i+1,mem_colPts.mpr ⟨by omega,hu,h⟩⟩
    · exact ⟨i,mem_colPts.mpr ⟨hi,by omega,h⟩⟩
  obtain ⟨k,hk2,hkN,hkA,hkfirst⟩ := first_color hAne
  have hk3 : 3≤ k := by
    by_contra hn
    have he : k=2 := by omega
    subst k
    exact hABC.1 (hkA.symm.trans h2)
  have hkprev : c (k-1)=C := by
    rcases three_colors A B C (c (k-1)) hABC with h|h|h
    · exact (hkfirst (k-1) (by omega) (by omega) h).elim
    · exact (hnAB ⟨k-1,by omega,by omega,Or.inr ⟨h,by simpa using hkA⟩⟩).elim
    · exact h
  have hCne : (colPts c 2 (k-1) C).Nonempty :=
    ⟨k-1,mem_colPts.mpr ⟨by omega,le_rfl,hkprev⟩⟩
  obtain ⟨j,hj2,hjk,hjC,hjfirst⟩ := first_color hCne
  have hj3 : 3≤ j := by
    by_contra hn
    have he : j=2 := by omega
    subst j
    exact hABC.2.2 (h2.symm.trans hjC)
  have hjprev : c (j-1)=B := by
    rcases three_colors A B C (c (j-1)) hABC with h|h|h
    · exact (hkfirst (j-1) (by omega) (by omega) h).elim
    · exact h
    · exact (hjfirst (j-1) (by omega) (by omega) h).elim
  have hpAB : HasPair c 1 k A B := ⟨1,le_rfl,by omega,Or.inl ⟨h1,h2⟩⟩
  have hpBC : HasPair c 1 k B C := ⟨j-1,by omega,by omega,Or.inl ⟨hjprev,by simpa using hjC⟩⟩
  have hpCA : HasPair c 1 k C A := ⟨k-1,by omega,by omega,Or.inl ⟨hkprev,by simpa using hkA⟩⟩
  have hkn := hm 1 k ha (hkN.trans hb) (all_of_three hABC hpAB hpBC hpCA)
  have he : k=N := by omega
  subst k
  exact ⟨A,B,C,⟨hABC,hk3,h1,h2,hkprev,hkA,fun i hi hN=> hkfirst i (by omega) hN⟩⟩

private theorem shape_reverse {c : ℤ→Color} {N : ℤ} {A B C : Color}
    (h : EndWord c N A B C) : EndWord (fun i=> c (N+1-i)) N A C B := by
  refine ⟨triple_swap A B C h.colors,h.len,?_,?_,?_,?_,?_⟩
  · simpa only [show N+1-1=N by ring] using h.last
  · simpa only [show N+1-2=N-1 by ring] using h.beforeLast
  · simpa only [show N+1-(N-1)=2 by ring] using h.second
  · simpa only [show N+1-N=1 by ring] using h.first
  · intro i hi hu
    exact h.inner _ (by omega) (by omega)

private theorem pow_left {c : ℤ→Color} {N : ℤ} {A B C : Color}
    (hr : RF c 1 N) (h : EndWord c N A B C) (i : ℕ) :
    1+(2:ℤ)^i< N → c (1+(2:ℤ)^i)=B := by
  induction i with
  | zero => intro _; simpa using h.second
  | succ i ih =>
    intro hlt
    have hp : 0<(2:ℤ)^i := by positivity
    rw [pow_succ] at hlt ⊢
    have hb := ih (by linarith)
    have H := rf_last hr (x:=1) (y:=1+(2:ℤ)^i) (z:=1+(2:ℤ)^i*2)
      (mem_Icc.mpr ⟨le_rfl,by omega⟩) (mem_Icc.mpr ⟨by linarith,by linarith⟩)
      (mem_Icc.mpr ⟨by linarith,hlt.le⟩) (by ring) (by rw [h.first,hb]; exact h.colors.1)
    rw [h.first,hb] at H
    exact H.resolve_left (h.inner _ (by linarith) hlt)

private theorem pow_right {c : ℤ→Color} {N : ℤ} {A B C : Color}
    (hr : RF c 1 N) (h : EndWord c N A B C) (i : ℕ) :
    1< N-(2:ℤ)^i → c (N-(2:ℤ)^i)=C := by
  induction i with
  | zero => intro _; simpa using h.beforeLast
  | succ i ih =>
    intro hlt
    have hp : 0<(2:ℤ)^i := by positivity
    rw [pow_succ] at hlt ⊢
    have hc := ih (by linarith)
    have H := rf_last hr (x:=N) (y:=N-(2:ℤ)^i) (z:=N-(2:ℤ)^i*2)
      (mem_Icc.mpr ⟨by omega,le_rfl⟩) (mem_Icc.mpr ⟨by linarith,by linarith⟩)
      (mem_Icc.mpr ⟨hlt.le,by linarith⟩) (by ring) (by rw [h.last,hc]; exact h.colors.2.1)
    rw [h.last,hc] at H
    exact H.resolve_left (h.inner _ hlt (by linarith))

private theorem first_C_before_B {c : ℤ→Color} {N k : ℤ} {A B C : Color}
    (h : EndWord c N A B C) (hkN : k< N)
    (hfirst : ∀ i, 2≤ i → i< k → c i≠C) {i : ℤ} (hi : 2≤ i) (hik : i< k) : c i=B := by
  rcases three_colors A B C (c i) h.colors with hA|hB|hC
  · exact (h.inner i (by omega) (hik.trans hkN) hA).elim
  · exact hB
  · exact (hfirst i hi hik hC).elim

private theorem first_C_even {c : ℤ→Color} {N : ℤ} {A B C : Color}
    (hr : RF c 1 N) (h : EndWord c N A B C) : ∃ k : ℤ, 3≤ k ∧ k< N ∧ c k=C ∧
      (∀ i, 2≤ i → i< k → c i≠C) ∧ k%2=0 := by
  have hn : (colPts c 2 (N-1) C).Nonempty :=
    ⟨N-1,mem_colPts.mpr ⟨by linarith [h.len],le_rfl,h.beforeLast⟩⟩
  obtain ⟨k,hk2,hkN,hkC,hfirst⟩ := first_color hn
  have hk3 : 3≤ k := by
    by_contra hx
    have he : k=2 := by omega
    subst k
    exact h.colors.2.2 (h.second.symm.trans hkC)
  refine ⟨k,hk3,by omega,hkC,hfirst,?_⟩
  by_contra ho
  let i := (1+k)/2
  have hi2 : 2≤ i := by dsimp [i]; omega
  have hik : i< k := by dsimp [i]; omega
  have hiB := first_C_before_B h (by omega) hfirst hi2 hik
  have H := rf_mid hr (x:=1) (y:=i) (z:=k) (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (by dsimp [i]; omega) (by rw [h.first,hkC]; exact h.colors.2.1)
  rw [h.first,hkC,hiB] at H
  exact H.elim h.colors.1.symm h.colors.2.2

private theorem even_middle {c : ℤ→Color} {N m : ℤ} {A B C : Color}
    (hr : RF c 1 N) (h : EndWord c N A B C) (he : N=2*m) :
    c m=C ∧ c (m+1)=B := by
  have hm : 2≤ m := by have := h.len; omega
  have hC := rf_mid hr (x:=1) (y:=m) (z:=N-1)
    (mem_Icc.mpr ⟨le_rfl,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
    (by rw [h.first,h.beforeLast]; exact h.colors.2.1)
  have hB := rf_mid hr (x:=2) (y:=m+1) (z:=N)
    (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (mem_Icc.mpr ⟨by omega,le_rfl⟩) (by omega)
    (by rw [h.second,h.last]; exact h.colors.1.symm)
  rw [h.first,h.beforeLast] at hC
  rw [h.second,h.last] at hB
  exact ⟨hC.resolve_left (h.inner _ (by omega) (by omega)),
    hB.resolve_right (h.inner _ (by omega) (by omega))⟩

/-- Even-length shaped words cannot extend even one step on either side. -/
private theorem even_no_left {c : ℤ→Color} {a b N m : ℤ} {A B C : Color}
    (hr : RF c a b) (ha : a≤1) (hb : N≤ b) (h : EndWord c N A B C) (he : N=2*m) : 1≤ a := by
  by_contra hn
  have ha0 : a≤0 := by omega
  have hrw := rf_restrict hr ha hb
  obtain ⟨k,hk3,hkN,hkC,hfirst,hke⟩ := first_C_even hrw h
  let i := k/2
  have hi2 : 2≤ i := by dsimp [i]; omega
  have hik : i< k := by dsimp [i]; omega
  have hiB := first_C_before_B h hkN hfirst hi2 hik
  obtain ⟨hmC,_⟩ := even_middle hrw h he
  have H1 := rf_last hr (x:=2) (y:=1) (z:=0)
    (mem_Icc.mpr ⟨by omega,by linarith [h.len]⟩) (mem_Icc.mpr ⟨by omega,by linarith [h.len]⟩)
    (mem_Icc.mpr ⟨ha0,by linarith [h.len]⟩) (by ring)
    (by rw [h.second,h.first]; exact h.colors.1.symm)
  have H2 := rf_last hr (x:=k) (y:=i) (z:=0)
    (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (mem_Icc.mpr ⟨ha0,by linarith [h.len]⟩) (by dsimp [i]; omega)
    (by rw [hkC,hiB]; exact h.colors.2.2.symm)
  have H3 := rf_last hr (x:=N) (y:=m) (z:=0)
    (mem_Icc.mpr ⟨by linarith [h.len],hb⟩) (mem_Icc.mpr ⟨by linarith [h.len],by linarith [h.len]⟩)
    (mem_Icc.mpr ⟨ha0,by linarith [h.len]⟩) (by omega)
    (by rw [h.last,hmC]; exact h.colors.2.1)
  rw [h.second,h.first] at H1
  rw [hkC,hiB] at H2
  rw [h.last,hmC] at H3
  rcases three_colors A B C (c 0) h.colors with h0|h0|h0
  · rw [h0] at H2; exact H2.elim h.colors.2.1 h.colors.1
  · rw [h0] at H3; exact H3.elim h.colors.1.symm h.colors.2.2
  · rw [h0] at H1; exact H1.elim h.colors.2.2.symm h.colors.2.1.symm

private theorem even_no_extensions {c : ℤ→Color} {a b N m : ℤ} {A B C : Color}
    (hr : RF c a b) (ha : a≤1) (hb : N≤ b) (h : EndWord c N A B C) (he : N=2*m) : a=1 ∧ b=N := by
  have hl := even_no_left hr ha hb h he
  have hh := even_no_left (rf_reflect (s:=N+1) hr) (a:=N+1-b) (b:=N+1-a)
    (by omega) (by omega) (shape_reverse h) he
  omega

private theorem word_length_ge_eight {c : ℤ→Color} {N : ℤ} {A B C : Color}
    (hr : RF c 1 N) (h : EndWord c N A B C) : 8≤ N := by
  by_contra hn
  have hc : N=3 ∨ N=4 ∨ N=5 ∨ N=6 ∨ N=7 := by have := h.len; omega
  rcases hc with he|he|he|he|he
  · have hc : c 2=C := by simpa [he] using h.beforeLast
    exact h.colors.2.2 (h.second.symm.trans hc)
  · have hb : c 3=B := by simpa using pow_left hr h 1 (by norm_num [he])
    have hc : c 3=C := by simpa [he] using h.beforeLast
    exact h.colors.2.2 (hb.symm.trans hc)
  · have hb : c 3=B := by simpa using pow_left hr h 1 (by norm_num [he])
    have hc : c 3=C := by simpa [he] using pow_right hr h 1 (by norm_num [he])
    exact h.colors.2.2 (hb.symm.trans hc)
  · have hb : c 5=B := by simpa using pow_left hr h 2 (by norm_num [he])
    have hc : c 5=C := by simpa [he] using h.beforeLast
    exact h.colors.2.2 (hb.symm.trans hc)
  · have hb : c 3=B := by simpa using pow_left hr h 1 (by norm_num [he])
    have hc : c 5=C := by simpa [he] using pow_right hr h 1 (by norm_num [he])
    have ha : c 7=A := by simpa [he] using h.last
    have H := rf_mid hr (x:=3) (y:=5) (z:=7) (mem_Icc.mpr ⟨by omega,by omega⟩)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
      (by norm_num) (by rw [hb,ha]; exact h.colors.1.symm)
    rw [hb,hc,ha] at H
    exact H.elim h.colors.2.2.symm h.colors.2.1.symm

private theorem shortest_reverse {c : ℤ→Color} {a b N : ℤ} (h : Shortest c a b N) :
    Shortest (fun i=> c (N+1-i)) (N+1-b) (N+1-a) N := by
  intro x y hx hy hxy
  have hxy' : AllAdj c (N+1-y) (N+1-x) := by
    intro X Y hXY
    exact hasPair_reflect.mp (hxy X Y hXY)
  have hh := h (N+1-y) (N+1-x) (by omega) (by omega) hxy'
  omega

private theorem no_left_double {c : ℤ→Color} {a b N d q : ℤ} {A B C : Color}
    (hr : RF c a b) (h : EndWord c N A B C) (ha : a≤1) (hb : N≤ b)
    (hm : Shortest c a b N) (hd : 0< d) (ha' : 2-d≤ a) (hN : 7*d+1≤ N)
    (hq2 : 2≤ q) (hqN : 2*q≤ N) (hqC : c q=C) : ¬ HasPair c a 1 A A := by
  intro hAA
  have hN8 : 8≤ N := by omega
  have hrw := rf_restrict hr ha hb
  have hCC2 : c (N-2)=C := by simpa using pow_right hrw h 1 (by omega)
  have hCC : HasPair c a (N-1) C C := ⟨N-2,by omega,by omega,Or.inl ⟨hCC2,by
    rw [show N-2+1=N-1 by ring]; exact h.beforeLast⟩⟩
  have hAA' : HasPair c a (N-1) A A := by
    obtain ⟨j,hj,hu,hp⟩ := hAA
    exact ⟨j,hj,by omega,hp⟩
  obtain ⟨x,hxa,hxN,hAC⟩ := doubles_force_pair (rf_restrict hr le_rfl (by omega : N-1≤ b))
    h.colors.2.1 hAA' hCC
  have hxlt : x<1 := by
    by_contra hn
    rcases hAC with ⟨hx,hx'⟩|⟨hx,hx'⟩
    · by_cases he : x=1
      · subst x
        exact h.colors.2.2 (h.second.symm.trans hx')
      · exact h.inner x (by omega) (by omega) hx
    · exact h.inner (x+1) (by omega) (by omega) hx'
  have hCne : (colPts c 2 q C).Nonempty := ⟨q,mem_colPts.mpr ⟨hq2,le_rfl,hqC⟩⟩
  obtain ⟨k,hk2,hkq,hkC,hkfirst⟩ := first_color hCne
  have hkN : k< N := by omega
  have hk3 : 3≤ k := by
    by_contra hn
    have he : k=2 := by omega
    subst k
    exact h.colors.2.2 (h.second.symm.trans hkC)
  have hkB := first_C_before_B h hkN hkfirst (i:=k-1) (by omega) (by omega)
  have hpAB : HasPair c a k A B := ⟨1,ha,by omega,Or.inl ⟨h.first,h.second⟩⟩
  have hpBC : HasPair c a k B C := ⟨k-1,by omega,by omega,Or.inl ⟨hkB,by simpa using hkC⟩⟩
  have hpCA : HasPair c a k C A := no_pair_symm.mp ⟨x,hxa,by omega,hAC⟩
  have hshort := hm a k le_rfl (by omega) (all_of_three h.colors hpAB hpBC hpCA)
  omega

private theorem spaced_no_double {c : ℤ→Color} {l u : ℤ} {A : Color} (h : ¬ HasPair c l u A A) :
    Spaced 2 (colPts c l u A) := by
  intro x hx y hy hxy
  obtain ⟨hxl,hxu,hxc⟩ := mem_colPts.mp hx
  obtain ⟨hyl,hyu,hyc⟩ := mem_colPts.mp hy
  by_contra hn
  have he : x+1=y := by omega
  exact h ⟨x,hxl,by omega,Or.inl ⟨hxc,he.symm ▸ hyc⟩⟩

private theorem count_A_ends {c : ℤ→Color} {a b N d : ℤ} {A B C : Color}
    (h : EndWord c N A B C) (ha : a≤1) (hb : N≤ b) (hd : d%2=0)
    (ha' : 2-d≤ a) (hb' : b≤ N+d-1) (hL : ¬ HasPair c a 1 A A) (hR : ¬ HasPair c N b A A) :
    ((colPts c a b A).card:ℤ)≤ d := by
  have he : colPts c a b A=colPts c a 1 A ∪ colPts c N b A := by
    ext x; constructor
    · intro hx
      obtain ⟨hxa,hxb,hxc⟩ := mem_colPts.mp hx
      by_cases hx1 : x≤1
      · exact mem_union.mpr (Or.inl (mem_colPts.mpr ⟨hxa,hx1,hxc⟩))
      · have hxN : N≤ x := by by_contra hh; exact h.inner x (by omega) (by omega) hxc
        exact mem_union.mpr (Or.inr (mem_colPts.mpr ⟨hxN,hxb,hxc⟩))
    · intro hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨hxa,hx1,hxc⟩ := mem_colPts.mp hx
        exact mem_colPts.mpr ⟨hxa,by linarith [h.len],hxc⟩
      · obtain ⟨hxN,hxb,hxc⟩ := mem_colPts.mp hx
        exact mem_colPts.mpr ⟨by linarith [h.len],hxb,hxc⟩
  have hdis : Disjoint (colPts c a 1 A) (colPts c N b A) := by
    rw [disjoint_left]
    intro x hx hy
    have hx1 := (mem_colPts.mp hx).2.1
    have hxN := (mem_colPts.mp hy).1
    linarith [h.len]
  have hleft := spaced_card_interval (colPts c a 1 A) 2 a 1 (by norm_num) (by omega)
    (fun x hx=>(mem_colPts.mp hx).1) (fun x hx=>(mem_colPts.mp hx).2.1) (spaced_no_double hL)
  have hright := spaced_card_interval (colPts c N b A) 2 N b (by norm_num) (by omega)
    (fun x hx=>(mem_colPts.mp hx).1) (fun x hx=>(mem_colPts.mp hx).2.1) (spaced_no_double hR)
  rw [he,card_union_of_disjoint hdis,Nat.cast_add]
  omega

/-- Odd length: compress by the largest power of two dividing N−1, obtaining
an even shaped word. Its two midpoint colours also locate a short prefix/suffix
with all adjacencies if any outside double A exists. -/
private theorem odd_word_bound {c : ℤ→Color} {a b N : ℤ} {A B C : Color}
    (hr : RF c a b) (ha : a≤1) (hb : N≤ b) (h : EndWord c N A B C)
    (hm : Shortest c a b N) (ho : N%2=1) : 6*((colPts c a b A).card:ℤ)≤ b-a+5 := by
  have hrw := rf_restrict hr ha hb
  have hN8 := word_length_ge_eight hrw h
  let n : ℕ := (N-1).toNat
  have hncast : (n:ℤ)=N-1 := Int.toNat_of_nonneg (by omega)
  have hnne : n≠0 := by intro he; rw [he,Nat.cast_zero] at hncast; omega
  obtain ⟨i,p,hpodd,hfac⟩ := Nat.exists_eq_two_pow_mul_odd hnne
  have hfacZ : N-1=(2:ℤ)^i*(p:ℤ) := by
    rw [← hncast]
    exact_mod_cast hfac
  have hpmod : (p:ℤ)%2=1 := by
    obtain ⟨k,hk⟩ := hpodd
    have hk' : (p:ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
    omega
  have hpPos : 0<(p:ℤ) := by
    have hp0 : 0≤(p:ℤ) := by positivity
    omega
  have hi : i≠0 := by
    intro he
    rw [he,pow_zero,one_mul] at hfacZ
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  let d : ℤ := (2:ℤ)^(j+1)
  have hdp : d=2*(2:ℤ)^j := by dsimp [d]; rw [pow_succ]; ring
  have hpw : 0<(2:ℤ)^j := by positivity
  have hd : 0< d := by linarith
  have hd2 : 2≤ d := by omega
  have hde : d%2=0 := by omega
  have hNd : N-1=d*(p:ℤ) := hfacZ
  have hN : N=1+(p:ℤ)*d := calc
    N = 1+(N-1) := by ring
    _ = _ := by rw [hNd,mul_comm d]
  have hp3 : 3≤(p:ℤ) := by
    by_contra hh
    have he : p=1 := by omega
    have hN' : N=1+2*(2:ℤ)^j := by simpa [he,hdp] using hN
    have hb' := pow_left hrw h j (by linarith)
    have hc' := pow_right hrw h j (by linarith)
    rw [show N-(2:ℤ)^j=1+(2:ℤ)^j by linarith] at hc'
    exact h.colors.2.2 (hb'.symm.trans hc')
  have hpd : d<(p:ℤ)*d := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show (1:ℤ)<p by omega) hd
  have h1d : 1+d<N := by rw [hN]; linarith
  have hNd1 : 1<N-d := by rw [hN]; linarith
  let g : ℤ→Color := fun i=> c (1-d+d*i)
  have hgW : EndWord g ((p:ℤ)+1) A B C := by
    refine ⟨h.colors,by omega,?_,?_,?_,?_,?_⟩
    · simpa [g,show 1-d+d*1=1 by ring] using h.first
    · have hbd := pow_left hrw h (j+1) h1d
      change c (1+d)=B at hbd
      simpa [g,show 1-d+d*2=1+d by ring] using hbd
    · have hcd := pow_right hrw h (j+1) hNd1
      change c (N-d)=C at hcd
      dsimp [g]
      rw [show (p:ℤ)+1-1=p by ring,show 1-d+d*(p:ℤ)=N-d by rw [hN]; ring]
      exact hcd
    · dsimp [g]
      rw [show 1-d+d*((p:ℤ)+1)=N by rw [hN]; ring]
      exact h.last
    · intro i h1 hu
      apply h.inner
      · nlinarith [mul_pos hd (show 0< i-1 by omega)]
      · rw [hN]
        nlinarith [mul_pos hd (show 0<(p:ℤ)+1-i by omega)]
  have hgRF : RF g 1 ((p:ℤ)+1) := by
    apply rf_affine hrw (1-d) d
    intro i hi
    obtain ⟨hi1,hiu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by nlinarith [mul_nonneg hd.le (show 0≤ i-1 by omega)],
      by rw [hN]; nlinarith [mul_nonneg hd.le (show 0≤(p:ℤ)+1-i by omega)]⟩
  have hp7 : 7≤(p:ℤ) := by have hh := word_length_ge_eight hgRF hgW; omega
  let m := ((p:ℤ)+1)/2
  have hme : (p:ℤ)+1=2*m := by dsimp [m]; omega
  have ha' : 2-d≤ a := by
    by_contra hn
    have hg0 : RF g 0 ((p:ℤ)+1) := by
      apply rf_affine hr (1-d) d
      intro i hi
      obtain ⟨hi1,hiu⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨by nlinarith [mul_nonneg hd.le hi1],
        by have H := mul_le_mul_of_nonneg_left hiu hd.le
           calc
             _ ≤ 1-d+d*((p:ℤ)+1) := by linarith
             _ = N := by rw [hN]; ring
             _ ≤ b := hb⟩
    have hh := even_no_left hg0 (by norm_num : (0:ℤ)≤1) le_rfl hgW hme
    omega
  have hb' : b≤ N+d-1 := by
    by_contra hn
    have hg1 : RF g 1 ((p:ℤ)+2) := by
      apply rf_affine hr (1-d) d
      intro i hi
      obtain ⟨hi1,hiu⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨by nlinarith [mul_nonneg hd.le (show 0≤ i-1 by omega)],
        by have H := mul_le_mul_of_nonneg_left hiu hd.le
           calc
             _ ≤ 1-d+d*((p:ℤ)+2) := by linarith
             _ = N+d := by rw [hN]; ring
             _ ≤ b := by omega⟩
    have hh := (even_no_extensions hg1 le_rfl (by omega) hgW hme).2
    omega
  obtain ⟨hmC,hmB⟩ := even_middle hgRF hgW hme
  let q := 1-d+d*m
  have hmul : d*((p:ℤ)+1)=d*(2*m) := congrArg (fun x : ℤ=> d*x) hme
  have hqgt : 1< q := by dsimp [q]; nlinarith [mul_pos hd (show 0< m-1 by omega)]
  have hq2 : 2≤ q := by omega
  have hqeq : 2*q=N+1-d := by
    dsimp [q]
    rw [hN]
    linear_combination -hmul
  have hqN : 2*q≤ N := by omega
  have hqC : c q=C := hmC
  have hNlarge : 7*d+1≤ N := by
    have H := mul_le_mul_of_nonneg_right hp7 hd.le
    rw [hN]
    linarith
  have hL := no_left_double hr h ha hb hm hd ha' hNlarge hq2 hqN hqC
  have hqrev : (fun i=> c (N+1-i)) q=B := by
    change c (N+1-q)=B
    have heq : N+1-q=1-d+d*(m+1) := by
      dsimp [q]
      rw [hN]
      linear_combination hmul
    rw [heq]
    exact hmB
  have hRrev := no_left_double (rf_reflect (s:=N+1) hr) (shape_reverse h) (by omega)
    (by omega) (shortest_reverse hm) hd (by omega) hNlarge hq2 hqN hqrev
  have hR : ¬ HasPair c N b A A := by
    intro hAA
    apply hRrev
    apply hasPair_reflect.mpr
    simpa only [show N+1-1=N by ring,show N+1-(N+1-b)=b by ring] using hAA
  have hcnt := count_A_ends h ha hb hde ha' hb' hL hR
  omega

/-- Axenovich--Fon-Der-Flaass §2.2, the nondominating case. -/
theorem non_dominant_small {c : ℤ→Color} {l u : ℤ} (hr : RF c l u) (hl : l≤ u)
    (hab : HasPair c l u 0 1) (hac : HasPair c l u 0 2) (hbc : HasPair c l u 1 2) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤ u-l+5 := by
  classical
  let S := ((Icc l u) ×ˢ (Icc l u)).filter (fun z : ℤ×ℤ => z.1≤ z.2 ∧ AllAdj c z.1 z.2)
  have hAll := all_of_three (A:=0) (B:=1) (C:=2) (by unfold Triple; norm_num) hab hbc (no_pair_symm.mp hac)
  have hS : S.Nonempty := ⟨(l,u),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,hl⟩,
    mem_Icc.mpr ⟨hl,le_rfl⟩⟩,hl,hAll⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image S (fun z : ℤ×ℤ=> z.2-z.1) hS
  obtain ⟨hzprod,hzle,hzAll⟩ := mem_filter.mp hz
  obtain ⟨hzl,hzu⟩ := mem_product.mp hzprod
  obtain ⟨hxl,hxu⟩ := mem_Icc.mp hzl
  obtain ⟨hyl,hyu⟩ := mem_Icc.mp hzu
  let s := z.1-1
  let g : ℤ→Color := fun i=> c (i+s)
  let a := l-s
  let b := u-s
  let N := z.2-z.1+1
  have ha : a≤1 := by dsimp [a,s]; omega
  have hb : N≤ b := by dsimp [N,b,s]; omega
  have hr' : RF g a b := rf_shift hr s
  have hW : AllAdj g 1 N := by
    intro X Y hXY
    have hh := (hasPair_shift (c:=c) (l:=z.1) (u:=z.2) (s:=s)).mpr (hzAll X Y hXY)
    rw [show z.1-s=1 by dsimp [s]; omega,show z.2-s=N by dsimp [s,N]; omega] at hh
    exact hh
  have hm : Shortest g a b N := by
    intro x y hx hy hxy
    have hxy' : AllAdj c (x+s) (y+s) := by
      intro X Y hXY
      apply (hasPair_shift (c:=c) (l:=x+s) (u:=y+s) (s:=s)).mp
      simpa [g] using hxy X Y hXY
    have hxylen := all_length hxy'
    have hxL : l≤ x+s := by dsimp [a] at hx; omega
    have hyU : y+s≤ u := by dsimp [b] at hy; omega
    have hmem : (x+s,y+s)∈S := mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hxL,by omega⟩,mem_Icc.mpr ⟨by omega,hyU⟩⟩,by omega,hxy'⟩
    have HH := hmin _ hmem
    dsimp [N]; omega
  obtain ⟨A,B,C,hshape⟩ := shortest_shape g a b N ha hb hW hm
  have hout : 6*((colPts g a b A).card:ℤ)≤ b-a+5 := by
    by_cases he : N%2=0
    · let m := N/2
      have hm' : N=2*m := by dsimp [m]; omega
      obtain ⟨ha',hb'⟩ := even_no_extensions hr' ha hb hshape hm'
      have hN8 := word_length_ge_eight (rf_restrict hr' ha hb) hshape
      have hsubset : colPts g a b A ⊆ {1,N} := by
        intro i hi
        obtain ⟨hi1,hiN,hic⟩ := mem_colPts.mp hi
        rw [ha'] at hi1
        rw [hb'] at hiN
        have he' : i=1 ∨ i=N := by
          by_contra hn
          push Not at hn
          exact hshape.inner i (by omega) (by omega) hic
        simpa using he'
      have hcard : (colPts g a b A).card≤2 := (card_le_card hsubset).trans (by
        simp [show (1:ℤ)≠N by omega])
      omega
    · exact odd_word_bound hr' ha hb hshape hm (by omega)
  refine ⟨A,?_⟩
  have hcard : (colPts g a b A).card=(colPts c l u A).card := colPts_shift_card c l u s A
  rw [hcard] at hout
  dsimp [a,b] at hout
  omega

end RainbowAmplification.AF
