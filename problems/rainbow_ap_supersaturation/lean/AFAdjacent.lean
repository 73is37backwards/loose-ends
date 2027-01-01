module
public import problems.rainbow_ap_supersaturation.lean.AFBasic
@[expose] public section

namespace RainbowAmplification.AF
open Finset

private theorem even_word_contradiction (c : ℤ→Color) (X Y : Color) (m k : ℤ)
    (hXY : X≠Y) (hm : 3≤m) (he : m=2*k-2)
    (hr : RF c 1 (m+1)) (h1 : c 1=X) (h2 : c 2=X)
    (hm0 : c m=Y) (hm1 : c (m+1)=Y) (hk0 : c k=Y)
    (hJ : ∀ i, 2≤ i → i+1≤m → (c i=X ∨ c i=Y) →
      (c (i+1)=X ∨ c (i+1)=Y) → False) : False := by
  have hk : 4≤k := by
    by_contra hn
    have H : k=3 := by omega
    exact hJ 2 (by omega) (by omega) (Or.inl h2) (Or.inr (by simpa [H] using hk0))
  have left (i : ℤ) (hi : 2≤ i) (hik : i<k) (hc : c i=X ∨ c i=Y) : c i=X := by
    rcases hc with h|h
    · exact h
    · have hith : i≠2 := by rintro rfl; exact hXY (h2.symm.trans h)
      have hA := rf_last hr (x:=1) (y:=i) (z:=2*i-1)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (by ring)
        (by rwa [h1,h])
      have hB := rf_last hr (x:=2) (y:=i) (z:=2*i-2)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (by ring)
        (by rwa [h2,h])
      rw [h1,h] at hA
      rw [h2,h] at hB
      exact (hJ (2*i-2) (by omega) (by omega) hB
        (by rwa [show 2*i-2+1=2*i-1 by omega])).elim
  have right (i : ℤ) (hik : k< i) (hi : i≤m) (hc : c i=X ∨ c i=Y) : c i=Y := by
    rcases hc with h|h
    · have hith : i≠m := by rintro rfl; exact hXY (h.symm.trans hm0)
      have hA := rf_last hr (x:=m) (y:=i) (z:=2*i-m)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (by ring)
        (by rw [hm0,h]; exact hXY.symm)
      have hB := rf_last hr (x:=m+1) (y:=i) (z:=2*i-m-1)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
        (mem_Icc.mpr ⟨by omega,by omega⟩) (by ring)
        (by rw [hm1,h]; exact hXY.symm)
      rw [hm0,h] at hA
      rw [hm1,h] at hB
      exact (hJ (2*i-m-1) (by omega) (by omega) hB.symm
        (by rw [show 2*i-m-1+1=2*i-m by omega]; exact hA.symm)).elim
    · exact h
  let S := (Icc 3 k).filter (fun i => c i=X ∨ c i=Y)
  let f : ℤ → ℤ := fun i => (2*k-i+2)/2
  have hkS : k∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,Or.inr hk0⟩
  have hmap : Set.MapsTo f (↑S : Set ℤ) (↑(S.erase k) : Set ℤ) := by
    intro i hi
    change i∈S at hi
    obtain ⟨hiI,hiJ⟩ := mem_filter.mp hi
    obtain ⟨hi3,hik⟩ := mem_Icc.mp hiI
    let j := 2*k-i
    have hjY : c j=Y := by
      by_cases hh : i=k
      · simp [j,hh,hk0,show 2*k-k=k by omega]
      · have hiX := left i (by omega) (by omega) hiJ
        have hR := rf_last hr (x:=i) (y:=k) (z:=j)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (mem_Icc.mpr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩)
          (by dsimp [j]; ring) (by rwa [hiX,hk0])
        rw [hiX,hk0] at hR
        exact right j (by dsimp [j]; omega) (by dsimp [j]; omega) hR
    have hf3 : 3≤f i := by dsimp [f]; omega
    have hfk : f i<k := by dsimp [f]; omega
    have hfJ : c (f i)=X ∨ c (f i)=Y := by
      by_cases hh : j%2=0
      · have H := rf_mid hr (x:=2) (y:=f i) (z:=j)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (mem_Icc.mpr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩)
          (by dsimp [j,f] at *; omega) (by rwa [h2,hjY])
        rwa [h2,hjY] at H
      · have H := rf_mid hr (x:=1) (y:=f i) (z:=j)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
          (mem_Icc.mpr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩)
          (by dsimp [j,f] at *; omega) (by rwa [h1,hjY])
        rwa [h1,hjY] at H
    exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨hf3,hfk.le⟩,hfJ⟩⟩
  have hinj : Set.InjOn f (↑S : Set ℤ) := by
    intro i hi j hj heq
    change i∈S at hi
    change j∈S at hj
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    by_contra hn
    have hh : i+1=j ∨ j+1=i := by dsimp [f] at heq; omega
    rcases hh with hh|hh
    · exact hJ i (by omega) (by omega) hic (hh.symm ▸ hjc)
    · exact hJ j (by omega) (by omega) hjc (hh.symm ▸ hic)
  have hc := card_le_card_of_injOn f hmap hinj
  rw [card_erase_of_mem hkS] at hc
  have hp := card_pos.mpr ⟨k,hkS⟩
  omega

/-- Two unlike double letters cannot have only mutually isolated occurrences
of their two colors between them (Axenovich--Fon-Der-Flaass, Lemma 1). -/
private theorem isolated_between_contradiction (c : ℤ→Color) (X Y : Color) (m : ℤ)
    (hXY : X≠Y) (hm : 2≤m) (hr : RF c 1 (m+1))
    (h1 : c 1=X) (h2 : c 2=X) (hm0 : c m=Y) (hm1 : c (m+1)=Y)
    (hJ : ∀ i, 2≤ i → i+1≤m → (c i=X ∨ c i=Y) →
      (c (i+1)=X ∨ c (i+1)=Y) → False) : False := by
  have hm' : 3≤m := by
    by_contra hn
    have he : m=2 := by omega
    rw [he] at hm0
    exact hXY (h2.symm.trans hm0)
  by_cases ho : m%2=1
  · let i := (m+1)/2
    have hleft := rf_mid hr (x:=1) (y:=i) (z:=m)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (by dsimp [i]; omega) (by rwa [h1,hm0])
    have hright := rf_mid hr (x:=2) (y:=i+1) (z:=m+1)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (by dsimp [i]; omega) (by rwa [h2,hm1])
    rw [h1,hm0] at hleft
    rw [h2,hm1] at hright
    exact hJ i (by dsimp [i]; omega) (by dsimp [i]; omega) hleft hright
  · let k := (m+2)/2
    have he : m=2*k-2 := by dsimp [k]; omega
    have hK := rf_mid hr (x:=2) (y:=k) (z:=m)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (by rwa [h2,hm0])
    rw [h2,hm0] at hK
    rcases hK with hk|hk
    · let g := fun i => c (m+2-i)
      have hg : RF g 1 (m+1) := by
        simpa [g,show 1+(m+1)=m+2 by ring] using rf_reverse hr
      have g1 : g 1=Y := by simpa [g,show m+2-1=m+1 by ring] using hm1
      have g2 : g 2=Y := by simpa [g] using hm0
      have gm : g m=X := by simpa [g,show m+2-m=2 by ring] using h2
      have gm1 : g (m+1)=X := by simpa [g,show m+2-(m+1)=1 by ring] using h1
      have gk : g k=X := by simpa [g,show m+2-k=k by omega] using hk
      have hgJ : ∀ i, 2≤ i → i+1≤m → (g i=Y ∨ g i=X) →
          (g (i+1)=Y ∨ g (i+1)=X) → False := by
        intro i hi hi' hA hB
        apply hJ (m+2-(i+1)) (by omega) (by omega)
        · exact hB.symm
        · simpa [g,show m+2-(i+1)+1=m+2-i by omega] using hA.symm
      exact even_word_contradiction g Y X m k hXY.symm hm' he hg g1 g2 gm gm1 gk hgJ
    · exact even_word_contradiction c X Y m k hXY hm' he hr h1 h2 hm0 hm1 hk hJ

private theorem ordered_double_contradiction {c : ℤ→Color} {l u x y : ℤ} {X Y : Color}
    (hr : RF c l u) (hXY : X≠Y) (hx : l≤x) (hy : y+1≤u) (hxy : x<y)
    (hx1 : c x=X) (hx2 : c (x+1)=X) (hy1 : c y=Y) (hy2 : c (y+1)=Y)
    (hno : ¬ HasPair c l u X Y)
    (hmin : ∀ a b, l≤a → a+1≤u → l≤b → b+1≤u →
      c a=X → c (a+1)=X → c b=Y → c (b+1)=Y → y-x≤|b-a|) : False := by
  let m := y-x+1
  let g := fun i => c (x-1+i)
  have hg : RF g 1 (m+1) := by
    simpa [g,one_mul] using rf_affine hr (x-1) 1 (a:=1) (b:=m+1) (fun i hi => by
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨by omega,by dsimp [m] at h2; omega⟩)
  have g1 : g 1=X := by simpa [g,show x-1+1=x by ring] using hx1
  have g2 : g 2=X := by simpa [g,show x-1+2=x+1 by ring] using hx2
  have gm : g m=Y := by simpa [g,m,show x-1+(y-x+1)=y by ring] using hy1
  have gm1 : g (m+1)=Y := by simpa [g,m,show x-1+(y-x+1+1)=y+1 by ring] using hy2
  have hgJ : ∀ i, 2≤ i → i+1≤m → (g i=X ∨ g i=Y) →
      (g (i+1)=X ∨ g (i+1)=Y) → False := by
    intro i hi hi' hA hB
    let a := x-1+i
    have ha : x<a := by dsimp [a]; omega
    have hay : a<y := by dsimp [a,m] at *; omega
    have haL : l≤a := by omega
    have haU : a+1≤u := by omega
    change c a=X ∨ c a=Y at hA
    change c (x-1+(i+1))=X ∨ c (x-1+(i+1))=Y at hB
    rw [show x-1+(i+1)=a+1 by dsimp [a]; ring] at hB
    rcases hA with hA|hA <;> rcases hB with hB|hB
    · have hh := hmin a y haL haU (by omega) hy hA hB hy1 hy2
      rw [abs_of_pos (by omega : 0<y-a)] at hh
      omega
    · exact hno ⟨a,haL,haU,Or.inl ⟨hA,hB⟩⟩
    · exact hno ⟨a,haL,haU,Or.inr ⟨hA,hB⟩⟩
    · have hh := hmin x a hx (by omega) haL haU hx1 hx2 hA hB
      rw [abs_of_pos (by omega : 0<a-x)] at hh
      omega
  exact isolated_between_contradiction g X Y m hXY (by dsimp [m]; omega)
    hg g1 g2 gm gm1 hgJ

/-- Axenovich--Fon-Der-Flaass (2004), Lemma 1. The proof uses a finite injection
in place of iterating the contracting midpoint map. -/
theorem doubles_force_pair {c : ℤ→Color} {l u : ℤ} {X Y : Color}
    (hr : RF c l u) (hXY : X≠Y) (hXX : HasPair c l u X X)
    (hYY : HasPair c l u Y Y) : HasPair c l u X Y := by
  classical
  by_contra hn
  obtain ⟨a,ha,hau,hAA⟩ := hXX
  obtain ⟨b,hb,hbu,hBB⟩ := hYY
  let S := ((Icc l (u-1)) ×ˢ (Icc l (u-1))).filter
    (fun z : ℤ×ℤ => c z.1=X ∧ c (z.1+1)=X ∧ c z.2=Y ∧ c (z.2+1)=Y)
  have hs : S.Nonempty := by
    refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,
      mem_Icc.mpr ⟨hb,by omega⟩⟩,?_⟩⟩
    exact ⟨hAA.elim And.left And.left,hAA.elim And.right And.right,
      hBB.elim And.left And.left,hBB.elim And.right And.right⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image S (fun z : ℤ×ℤ => |z.2-z.1|) hs
  obtain ⟨hz0,hx1,hx2,hy1,hy2⟩ := mem_filter.mp hz
  obtain ⟨hx0,hy0⟩ := mem_product.mp hz0
  obtain ⟨hxl,hxu⟩ := mem_Icc.mp hx0
  obtain ⟨hyl,hyu⟩ := mem_Icc.mp hy0
  have hmin' : ∀ a b, l≤a → a+1≤u → l≤b → b+1≤u →
      c a=X → c (a+1)=X → c b=Y → c (b+1)=Y → |z.2-z.1|≤|b-a| := by
    intro a b ha hab hb hbb h1 h2 h3 h4
    exact hmin (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,
      mem_Icc.mpr ⟨hb,by omega⟩⟩,h1,h2,h3,h4⟩)
  have hzneq : z.1≠z.2 := by intro hh; exact hXY (hx1.symm.trans (hh.symm ▸ hy1))
  rcases lt_or_gt_of_ne hzneq with hh|hh
  · apply ordered_double_contradiction hr hXY hxl (by omega : z.2+1≤u) hh hx1 hx2 hy1 hy2 hn
    simpa only [abs_of_pos (sub_pos.mpr hh)] using hmin'
  · apply ordered_double_contradiction hr hXY.symm hyl (by omega : z.1+1≤u) hh hy1 hy2 hx1 hx2
      (fun h => hn (no_pair_symm.mp h))
    intro a b ha hab hb hbb h1 h2 h3 h4
    have hh' := hmin' b a hb hbb ha hab h3 h4 h1 h2
    rw [abs_of_neg (sub_neg.mpr hh),abs_sub_comm a b] at hh'
    omega

end RainbowAmplification.AF
