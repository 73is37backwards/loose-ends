module
public import problems.rainbow_ap_supersaturation.lean.AFAdjacent
@[expose] public section

namespace RainbowAmplification.AF
open Finset

def NoAdjOther (c : ℤ→Color) (l u : ℤ) (A : Color) : Prop :=
  ∀ i, l≤ i → i+1≤u → c i≠A → c (i+1)≠A → False

def HasGapTwo (c : ℤ→Color) (l u : ℤ) (A : Color) : Prop :=
  ∃ i, l≤ i ∧ i+2≤u ∧ c i=A ∧ c (i+2)=A

theorem no_adj_other {c : ℤ→Color} {l u : ℤ} {A B C : Color} (h : Triple A B C)
    (hBC : ¬ HasPair c l u B C) (hBB : ¬ HasPair c l u B B)
    (hCC : ¬ HasPair c l u C C) : NoAdjOther c l u A := by
  intro i hi hu h1 h2
  rcases three_colors A B C (c i) h with hA|hB|hC
  · exact h1 hA
  · rcases three_colors A B C (c (i+1)) h with hA'|hB'|hC'
    · exact h2 hA'
    · exact hBB ⟨i,hi,hu,Or.inl ⟨hB,hB'⟩⟩
    · exact hBC ⟨i,hi,hu,Or.inl ⟨hB,hC'⟩⟩
  · rcases three_colors A B C (c (i+1)) h with hA'|hB'|hC'
    · exact h2 hA'
    · exact hBC ⟨i,hi,hu,Or.inr ⟨hC,hB'⟩⟩
    · exact hCC ⟨i,hi,hu,Or.inl ⟨hC,hC'⟩⟩

private theorem cross_gap_ordered {c : ℤ→Color} {l u x y : ℤ} {B C : Color}
    (hr : RF c l u) (hBC : B≠C) (hno : ¬ HasPair c l u B C)
    (hx : x∈colPts c l u B) (hy : y∈colPts c l u C) (hxy : x<y) : x+3≤y := by
  obtain ⟨hxl,hxu,hxc⟩ := mem_colPts.mp hx
  obtain ⟨hyl,hyu,hyc⟩ := mem_colPts.mp hy
  by_contra hn
  have he : y=x+1 ∨ y=x+2 := by omega
  rcases he with he|he
  · subst y
    exact hno ⟨x,hxl,hyu,Or.inl ⟨hxc,hyc⟩⟩
  · subst y
    have H := rf_mid hr (x:=x) (y:=x+1) (z:=x+2)
      (mem_Icc.mpr ⟨hxl,hxu⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
      (mem_Icc.mpr ⟨hyl,hyu⟩) (by ring) (by rwa [hxc,hyc])
    rw [hxc,hyc] at H
    rcases H with H|H
    · exact hno ⟨x+1,by omega,by omega,Or.inl ⟨H,by simpa only [show x+1+1=x+2 by ring] using hyc⟩⟩
    · exact hno ⟨x,hxl,by omega,Or.inl ⟨hxc,H⟩⟩

theorem cross_gap {c : ℤ→Color} {l u x y : ℤ} {B C : Color}
    (hr : RF c l u) (hBC : B≠C) (hno : ¬ HasPair c l u B C)
    (hx : x∈colPts c l u B) (hy : y∈colPts c l u C) : 3≤|y-x| := by
  have hne : x≠y := by
    intro he
    exact hBC ((mem_colPts.mp hx).2.2.symm.trans (he.symm ▸ (mem_colPts.mp hy).2.2))
  rcases lt_or_gt_of_ne hne with hh|hh
  · have H := cross_gap_ordered hr hBC hno hx hy hh
    rw [abs_of_pos (sub_pos.mpr hh)]
    omega
  · have H := cross_gap_ordered hr hBC.symm (fun h => hno (no_pair_symm.mp h)) hy hx hh
    rw [abs_of_neg (sub_neg.mpr hh)]
    omega

theorem gap_two_same {c : ℤ→Color} {l u x : ℤ} {A : Color}
    (hr : RF c l u) (hNA : NoAdjOther c l u A)
    (hx : x∈otherPts c l u A) (hy : x+2∈otherPts c l u A) :
    c x=c (x+2) := by
  obtain ⟨h1,h2,h3⟩ := mem_otherPts.mp hx
  obtain ⟨h4,h5,h6⟩ := mem_otherPts.mp hy
  have hm : c (x+1)=A := by
    by_contra H
    exact hNA x h1 (by omega) h3 H
  by_contra H
  have hh := rf_mid hr (x:=x) (y:=x+1) (z:=x+2)
    (mem_Icc.mpr ⟨h1,h2⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (mem_Icc.mpr ⟨h4,h5⟩) (by ring) H
  rw [hm] at hh
  exact hh.elim (fun h => h3 h.symm) (fun h => h6 h.symm)

theorem gap_two_parity {c : ℤ→Color} {l u i j : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hNA : NoAdjOther c l u A)
    (hi : l≤ i) (hi' : i+2≤u) (hB : c i=B) (hB' : c (i+2)=B)
    (hj : j∈colPts c l u C) : j%2≠i%2 := by
  obtain ⟨hjl,hju,hC⟩ := mem_colPts.mp hj
  intro hh
  let k := (i+j)/2
  have hM := rf_mid hr (x:=i) (y:=k) (z:=j)
    (mem_Icc.mpr ⟨hi,by omega⟩) (mem_Icc.mpr ⟨by dsimp [k]; omega,by dsimp [k]; omega⟩)
    (mem_Icc.mpr ⟨hjl,hju⟩) (by dsimp [k]; omega) (by rw [hB,hC]; exact h.2.2)
  have hM' := rf_mid hr (x:=i+2) (y:=k+1) (z:=j)
    (mem_Icc.mpr ⟨by omega,hi'⟩) (mem_Icc.mpr ⟨by dsimp [k]; omega,by dsimp [k]; omega⟩)
    (mem_Icc.mpr ⟨hjl,hju⟩) (by dsimp [k]; omega) (by rw [hB',hC]; exact h.2.2)
  rw [hB,hC] at hM
  rw [hB',hC] at hM'
  exact hNA k (by dsimp [k]; omega) (by dsimp [k]; omega)
    (hM.elim (fun h0=>h0.trans_ne h.1.symm) (fun h0=>h0.trans_ne h.2.1.symm))
    (hM'.elim (fun h0=>h0.trans_ne h.1.symm) (fun h0=>h0.trans_ne h.2.1.symm))

theorem isolated_no_gaps {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hNA : NoAdjOther c l u A)
    (hl : l≤u) (hB : ¬ HasGapTwo c l u B) (hC : ¬ HasGapTwo c l u C) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤u-l+5 := by
  let S := otherPts c l u A
  have hsp : Spaced 3 S := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨hxl,hxu,hxc⟩ := mem_otherPts.mp hx
    obtain ⟨hyl,hyu,hyc⟩ := mem_otherPts.mp hy
    have he : y=x+1 ∨ y=x+2 := by omega
    rcases he with he|he
    · exact hNA x hxl (by omega) hxc (he ▸ hyc)
    · subst y
      have hh := gap_two_same hr hNA hx hy
      rcases three_colors A B C (c x) h with hA|hB'|hC'
      · exact hxc hA
      · exact hB ⟨x,hxl,hyu,hB',hh.symm.trans hB'⟩
      · exact hC ⟨x,hxl,hyu,hC',hh.symm.trans hC'⟩
  have hh := spaced_card_interval S 3 l u (by omega) (by omega)
    (fun x hx=>(mem_otherPts.mp hx).1) (fun x hx=>(mem_otherPts.mp hx).2.1) hsp
  change 3*((otherPts c l u A).card:ℤ)≤_ at hh
  rw [otherPts_card c l u A B C h,Nat.cast_add] at hh
  by_cases hB' : 6*((colPts c l u B).card:ℤ)≤u-l+5
  · exact ⟨B,hB'⟩
  · exact ⟨C,by omega⟩

/-- If only one of the isolated nondominant colors has a gap-two pair,
charge each point of the other color twice on its parity lattice. -/
theorem one_gap_packing {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hNA : NoAdjOther c l u A)
    (hno : ¬ HasPair c l u B C) (hl : l≤u) (hg : HasGapTwo c l u B)
    (hc : ¬ HasGapTwo c l u C) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤u-l+5 := by
  classical
  obtain ⟨i,hi,hi',hB,hB'⟩ := hg
  let p := 1-i%2
  let S := colPts c l u B
  let T := colPts c l u C
  let f : ℤ→ℤ := fun x => if x%2=p then x else x+1
  let U := (S.image f ∪ T) ∪ T.image (fun x=>x+2)
  have fnear (x : ℤ) : f x=x ∨ f x=x+1 := by dsimp [f]; split <;> tauto
  have fpar (x : ℤ) : f x%2=p := by
    dsimp [f]
    split <;> dsimp [p] at * <;> omega
  have tpar (x : ℤ) (hx : x∈T) : x%2=p := by
    have H := gap_two_parity h hr hNA hi hi' hB hB' hx
    dsimp [p]
    omega
  have hfi : Set.InjOn f (↑S : Set ℤ) := by
    intro x hx y hy he
    change x∈S at hx
    change y∈S at hy
    obtain ⟨hxl,hxu,hxc⟩ := mem_colPts.mp hx
    obtain ⟨hyl,hyu,hyc⟩ := mem_colPts.mp hy
    by_contra hn
    have hh : x+1=y ∨ y+1=x := by
      rcases fnear x with h0|h0 <;> rcases fnear y with h1|h1 <;> omega
    rcases hh with hh|hh
    · exact hNA x hxl (by omega) (hxc.trans_ne h.1.symm) (hh.symm ▸ hyc.trans_ne h.1.symm)
    · exact hNA y hyl (by omega) (hyc.trans_ne h.1.symm) (hh.symm ▸ hxc.trans_ne h.1.symm)
  have hd1 : Disjoint (S.image f) T := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have H := cross_gap hr h.2.2 hno hb hy
    have H' : |f b-b|≤2 := abs_le.mpr (by rcases fnear b with hh|hh <;> omega)
    omega
  have hd2 : Disjoint (S.image f) (T.image (fun x=>x+2)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,he⟩ := mem_image.mp hy
    have H := cross_gap hr h.2.2 hno hb ha
    have H' : |a-b|≤2 := abs_le.mpr (by rcases fnear b with hh|hh <;> omega)
    omega
  have hd3 : Disjoint T (T.image (fun x=>x+2)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨hl1,_,hc1⟩ := mem_colPts.mp ha
    obtain ⟨_,hu2,hc2⟩ := mem_colPts.mp hx
    exact hc ⟨a,hl1,hu2,hc1,hc2⟩
  have hd : Disjoint (S.image f ∪ T) (T.image (fun x=>x+2)) := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hx|hx
    · exact disjoint_left.mp hd2 hx hy
    · exact disjoint_left.mp hd3 hx hy
  have hcard : U.card=S.card+T.card+T.card := by
    dsimp [U]
    rw [card_union_of_disjoint hd,card_union_of_disjoint hd1,card_image_of_injOn hfi,
      card_image_of_injective _ (fun x y h=>by omega)]
  have hU (x : ℤ) (hx : x∈U) : l≤x ∧ x≤u+2 ∧ x%2=p := by
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        obtain ⟨hb1,hb2,_⟩ := mem_colPts.mp hb
        refine ⟨?_,?_,fpar b⟩ <;> rcases fnear b with h0|h0 <;> omega
      · obtain ⟨h1,h2,_⟩ := mem_colPts.mp hx
        exact ⟨h1,by omega,tpar x hx⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2,_⟩ := mem_colPts.mp ha
      have H := tpar a ha
      exact ⟨by omega,by omega,by omega⟩
  have hsp : Spaced 2 U := fun x hx y hy hxy => by
    have H1 := (hU x hx).2.2
    have H2 := (hU y hy).2.2
    omega
  have H := spaced_card_interval U 2 l (u+2) (by omega) (by omega)
    (fun x hx=>(hU x hx).1) (fun x hx=>(hU x hx).2.1) hsp
  rw [hcard,Nat.cast_add,Nat.cast_add] at H
  change 2*(((colPts c l u B).card:ℤ)+_+_)≤_ at H
  by_cases hB' : 6*((colPts c l u B).card:ℤ)≤u-l+5
  · exact ⟨B,hB'⟩
  · exact ⟨C,by change 2*(((colPts c l u B).card:ℤ)+((colPts c l u C).card:ℤ)+
        ((colPts c l u C).card:ℤ))≤_ at H; omega⟩

end RainbowAmplification.AF
