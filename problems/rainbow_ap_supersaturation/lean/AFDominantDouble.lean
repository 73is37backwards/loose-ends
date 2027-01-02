module
public import problems.rainbow_ap_supersaturation.lean.AFDominantBasic
@[expose] public section

namespace RainbowAmplification.AF
open Finset

private theorem reflect_double {c : ℤ→Color} {l u i k : ℤ} {B C : Color}
    (hr : RF c l u) (hBC : B≠C) (hno : ¬ HasPair c l u B C)
    (hCC : ¬ HasPair c l u C C)
    (hi : l≤ i) (hi' : i+1≤ u) (hBi : c i=B) (hBi' : c (i+1)=B)
    (hk : k∈colPts c l u C)
    (ha : l≤2*k-i-1) (hb : 2*k-i≤ u) :
    c (2*k-i-1)=B ∧ c (2*k-i)=B := by
  obtain ⟨hkl,hku,hkc⟩ := mem_colPts.mp hk
  have H1 := rf_last hr (x:=i+1) (y:=k) (z:=2*k-i-1)
    (mem_Icc.mpr ⟨by omega,hi'⟩) (mem_Icc.mpr ⟨hkl,hku⟩)
    (mem_Icc.mpr ⟨ha,by omega⟩) (by ring) (by rwa [hBi',hkc])
  have H2 := rf_last hr (x:=i) (y:=k) (z:=2*k-i)
    (mem_Icc.mpr ⟨hi,by omega⟩) (mem_Icc.mpr ⟨hkl,hku⟩)
    (mem_Icc.mpr ⟨by omega,hb⟩) (by ring) (by rwa [hBi,hkc])
  rw [hBi',hkc] at H1
  rw [hBi,hkc] at H2
  rcases H1 with H1|H1 <;> rcases H2 with H2|H2
  · exact ⟨H1,H2⟩
  · exact (hno ⟨2*k-i-1,ha,by omega,Or.inl ⟨H1,by simpa only [show 2*k-i-1+1=2*k-i by ring] using H2⟩⟩).elim
  · exact (hno ⟨2*k-i-1,ha,by omega,Or.inr ⟨H1,by simpa only [show 2*k-i-1+1=2*k-i by ring] using H2⟩⟩).elim
  · exact (hCC ⟨2*k-i-1,ha,by omega,Or.inl ⟨H1,by simpa only [show 2*k-i-1+1=2*k-i by ring] using H2⟩⟩).elim

private theorem inner_no_cut {c : ℤ→Color} {l u a b : ℤ} {B C : Color}
    (hr : RF c l u) (hBC : B≠C) (hno : ¬ HasPair c l u B C)
    (hCC : ¬ HasPair c l u C C) (hal : l≤ a-1) (hbu : b+1≤ u) (hab : a≤ b)
    (ha0 : c (a-1)=B) (ha : c a=B) (hb : c b=B) (hb1 : c (b+1)=B)
    (hn : ¬ HasPair c a b B B) :
    6*((colPts c a b C).card:ℤ)≤ b-a+1 := by
  let S := colPts c a b C
  have H (k : ℤ) (hk : k∈S) : a+3≤ k ∧ k+3≤ b ∧ 2*k=a+b := by
    obtain ⟨hka,hkb,hkc⟩ := mem_colPts.mp hk
    have hk' : k∈colPts c l u C := mem_colPts.mpr ⟨by omega,by omega,hkc⟩
    have H1 := cross_gap hr hBC hno (mem_colPts.mpr ⟨by omega,by omega,ha⟩) hk'
    have H2 := cross_gap hr hBC hno (mem_colPts.mpr ⟨by omega,by omega,hb⟩) hk'
    rw [abs_of_nonneg (by omega : 0≤ k-a)] at H1
    rw [abs_of_nonpos (by omega : k-b≤0)] at H2
    refine ⟨by omega,by omega,?_⟩
    by_contra he
    rcases lt_or_gt_of_ne he with hh|hh
    · have hR := reflect_double hr hBC hno hCC (i:=a-1) hal (by omega) ha0
        (by simpa only [sub_add_cancel] using ha) hk' (by omega) (by omega)
      exact hn ⟨2*k-(a-1)-1,by omega,by omega,Or.inl ⟨hR.1,
        by simpa only [show 2*k-(a-1)-1+1=2*k-(a-1) by ring] using hR.2⟩⟩
    · have hR := reflect_double hr hBC hno hCC (i:=b) (by omega) hbu hb hb1 hk'
        (by omega) (by omega)
      exact hn ⟨2*k-b-1,by omega,by omega,Or.inl ⟨hR.1,
        by simpa only [show 2*k-b-1+1=2*k-b by ring] using hR.2⟩⟩
  by_cases hs : S.Nonempty
  · have hc : S.card≤1 := card_le_one.mpr (fun x hx y hy => by have hx' := H x hx; have hy' := H y hy; omega)
    obtain ⟨k,hk⟩ := hs
    have HH := H k hk
    change 6*(S.card:ℤ)≤_
    omega
  · change 6*(S.card:ℤ)≤_
    simp [not_nonempty_iff_eq_empty.mp hs]
    omega

/-- Cut successively at internal BB adjacencies. Every inner segment still
has a BB across each endpoint. -/
private theorem inner_bound {c : ℤ→Color} {l u : ℤ} {B C : Color}
    (hr : RF c l u) (hBC : B≠C) (hno : ¬ HasPair c l u B C)
    (hCC : ¬ HasPair c l u C C) (a b : ℤ) (hal : l≤ a-1) (hbu : b+1≤ u) (hab : a≤ b)
    (ha0 : c (a-1)=B) (ha : c a=B) (hb : c b=B) (hb1 : c (b+1)=B) :
    6*((colPts c a b C).card:ℤ)≤ b-a+1 := by
  by_cases h : HasPair c a b B B
  · obtain ⟨k,hka,hkb,hC⟩ := h
    have hk1 := hC.elim And.left And.left
    have hk2 := hC.elim And.right And.right
    have H1 := inner_bound hr hBC hno hCC a k hal (by omega) hka ha0 ha hk1 hk2
    have H2 := inner_bound hr hBC hno hCC (k+1) b (by omega) hbu hkb
      (by simpa only [add_sub_cancel_right] using hk1) hk2 hb hb1
    rw [colPts_split c a b k C ⟨hka,by omega⟩,Nat.cast_add]
    omega
  · exact inner_no_cut hr hBC hno hCC hal hbu hab ha0 ha hb hb1 h
termination_by (b-a).toNat
decreasing_by all_goals omega

/-- End segments: the midpoint map into isolated nondominant positions
supplies the endpoint correction in the density estimate. -/
private theorem left_end_bound {c : ℤ→Color} {l u a b : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hno : ¬ HasPair c l u B C)
    (hCC : ¬ HasPair c l u C C) (hal : l≤ a) (hbu : b+1≤ u) (hab : a≤ b)
    (hb : c b=B) (hb1 : c (b+1)=B) (hn : ¬ HasPair c a b B B) :
    6*((colPts c a b C).card:ℤ)≤ b-a+2 := by
  classical
  let S := colPts c a b C
  have hNA := no_adj_other h (no_pair_restrict hno hal (by omega)) hn
    (no_pair_restrict hCC hal (by omega))
  have Cbounds (x : ℤ) (hx : x∈S) : a≤ x ∧ x+3≤ b ∧ 2*x≤ a+b := by
    obtain ⟨hxa,hxb,hxc⟩ := mem_colPts.mp hx
    have hxg : x∈colPts c l u C := mem_colPts.mpr ⟨by omega,by omega,hxc⟩
    have hh := cross_gap hr h.2.2 hno (mem_colPts.mpr ⟨by omega,by omega,hb⟩) hxg
    rw [abs_of_nonpos (by omega : x-b≤0)] at hh
    refine ⟨hxa,by omega,?_⟩
    by_contra H
    have hR := reflect_double hr h.2.2 hno hCC (i:=b) (by omega) hbu hb hb1 hxg
      (by omega) (by omega)
    exact hn ⟨2*x-b-1,by omega,by omega,Or.inl ⟨hR.1,
      by simpa only [show 2*x-b-1+1=2*x-b by ring] using hR.2⟩⟩
  let f : ℤ→ℤ := fun x => (b+x+1)/2
  have fB (x : ℤ) (hx : x∈S) : f x∈otherPts c a b A := by
    obtain ⟨ha,hxb,hhalf⟩ := Cbounds x hx
    have hxc := (mem_colPts.mp hx).2.2
    have fcol : c (f x)=B ∨ c (f x)=C := by
      by_cases he : (b+x)%2=0
      · have H := rf_mid hr (x:=b) (y:=f x) (z:=x)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (by dsimp [f]; omega) (by rw [hb,hxc]; exact h.2.2)
        rwa [hb,hxc] at H
      · have H := rf_mid hr (x:=b+1) (y:=f x) (z:=x)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩)
          (mem_Icc.mpr ⟨by omega,by omega⟩) (by dsimp [f]; omega) (by rw [hb1,hxc]; exact h.2.2)
        rwa [hb1,hxc] at H
    exact mem_otherPts.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega,
      fcol.elim (fun h0=> h0.trans_ne h.1.symm) (fun h0=> h0.trans_ne h.2.1.symm)⟩
  have hspC : Spaced 3 S := by
    intro x hx y hy hxy
    by_contra N
    obtain ⟨hxl,hxu,hxc⟩ := mem_colPts.mp hx
    obtain ⟨hyl,hyu,hyc⟩ := mem_colPts.mp hy
    have H : y=x+1 ∨ y=x+2 := by omega
    rcases H with H|H
    · exact hCC ⟨x,by omega,by omega,Or.inl ⟨hxc,H.symm ▸ hyc⟩⟩
    · have h1 := mem_otherPts.mp (fB x hx)
      have h2 := mem_otherPts.mp (fB y hy)
      have he : f y=f x+1 := by dsimp [f]; omega
      exact hNA (f x) h1.1 (by omega) h1.2.2 (he ▸ h2.2.2)
  have fmono : Monotone f := by intro x y hh; dsimp [f]; omega
  have hfij : Set.InjOn f (↑S : Set ℤ) := by
    intro x hx y hy he
    change x∈S at hx
    change y∈S at hy
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · have H := hspC x hx y hy hlt
      dsimp [f] at he
      omega
    · exact hlt
    · have H := hspC y hy x hx hlt
      dsimp [f] at he
      omega
  let T := S.image f
  have hTcard : T.card=S.card := card_image_of_injOn hfij
  have hTsp : Spaced 2 T := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2,h3⟩ := mem_otherPts.mp (fB i hi)
    obtain ⟨h4,h5,h6⟩ := mem_otherPts.mp (fB j hj)
    by_contra H
    have he : f j=f i+1 := by omega
    exact hNA (f i) h1 (by omega) h3 (he ▸ h6)
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    let K := S.max' hs
    have hmS : m∈S := S.min'_mem hs
    have hKS : K∈S := S.max'_mem hs
    have Hm := Cbounds m hmS
    have HK := Cbounds K hKS
    have hTnon : T.Nonempty := ⟨f K,mem_image_of_mem f hKS⟩
    have alle (x : ℤ) (hx : x∈S) : K≤ f x := by
      have hh := Cbounds x hx
      dsimp [f]
      omega
    have greater_B (x : ℤ) (hx : x∈S) (hh : K< f x) : c (f x)=B := by
      obtain ⟨h1,h2,h3⟩ := mem_otherPts.mp (fB x hx)
      rcases three_colors A B C (c (f x)) h with hA|hB|hC
      · exact (h3 hA).elim
      · exact hB
      · have H := S.le_max' (f x) (mem_colPts.mpr ⟨h1,h2,hC⟩)
        omega
    have hfKgt : K< f K := by dsimp [f]; omega
    have fK_B := greater_B K hKS hfKgt
    have hfKhi : f K≤ b-2 := by
      by_contra hh
      have he : f K=b-1 := by dsimp [f] at *; omega
      exact hn ⟨f K,(mem_otherPts.mp (fB K hKS)).1,by omega,
        Or.inl ⟨fK_B,by rwa [show f K+1=b by omega]⟩⟩
    have fg3 (x : ℤ) (hx : x∈S) (hgt : K< f x) : K+3≤ f x := by
      obtain ⟨h1,h2,_⟩ := mem_otherPts.mp (fB x hx)
      have h3 := greater_B x hx hgt
      have HH : 3≤|K-f x| := cross_gap hr h.2.2 hno
          (mem_colPts.mpr ⟨by omega,by omega,h3⟩)
          (mem_colPts.mpr ⟨by omega,by omega,(mem_colPts.mp hKS).2.2⟩)
      rw [abs_of_neg (by omega : K-f x<0)] at HH
      omega
    have hlo (y : ℤ) (hy : y∈T) : f m≤ y := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact fmono (S.min'_le x hx)
    have hhi (y : ℤ) (hy : y∈T) : y≤ f K := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact fmono (S.le_max' x hx)
    have hsp := spaced_card T 2 (f m) (f K) (by omega) hTnon hlo hhi hTsp
    rw [hTcard] at hsp
    change 6*(S.card:ℤ)≤_
    by_cases Hgt : K< f m
    · have H1 := fg3 m hmS Hgt
      have H2 : K≥ a+4*(S.card:ℤ)-5 := by dsimp [f] at hsp; omega
      omega
    · have hEq : f m=K := by have H := alle m hmS; omega
      have hEq1 : m=a ∧ b=2*K-a := by dsimp [f] at hEq; omega
      let U := T.erase K
      have hKin : K∈T := hEq ▸ mem_image_of_mem f hmS
      have hUnon : U.Nonempty := ⟨f K,mem_erase.mpr ⟨by omega,mem_image_of_mem f hKS⟩⟩
      have hUcard : U.card=T.card-1 := card_erase_of_mem hKin
      have hUlo (y : ℤ) (hy : y∈U) : K+3≤ y := by
        obtain ⟨hneq,hy⟩ := mem_erase.mp hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        have H := alle x hx
        exact fg3 x hx (by omega)
      have hUhi (y : ℤ) (hy : y∈U) : y≤ f K := hhi y (mem_erase.mp hy).2
      have hUsp : Spaced 2 U := fun x hx y hy=> hTsp x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
      have H := spaced_card U 2 (K+3) (f K) (by omega) hUnon hUlo hUhi hUsp
      have hp := card_pos.mpr hUnon
      rw [hUcard,hTcard] at H hp
      dsimp [f] at H
      omega
  · change 6*(S.card:ℤ)≤_
    simp [not_nonempty_iff_eq_empty.mp hs]
    omega

private theorem right_end_bound {c : ℤ→Color} {l u a : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hno : ¬ HasPair c l u B C)
    (hCC : ¬ HasPair c l u C C) (hal : l≤ a-1) (hau : a≤ u)
    (ha0 : c (a-1)=B) (ha : c a=B) (hn : ¬ HasPair c a u B B) :
    6*((colPts c a u C).card:ℤ)≤ u-a+2 := by
  let g := fun i=> c (l+u-i)
  let b := l+u-a
  have hg : RF g l u := rf_reverse hr
  have hgno : ¬ HasPair g l u B C := fun h=> hno (hasPair_reverse.mp h)
  have hgCC : ¬ HasPair g l u C C := fun h=> hCC (hasPair_reverse.mp h)
  have hgb : g b=B := by simpa [g,b,show l+u-(l+u-a)=a by ring] using ha
  have hgb1 : g (b+1)=B := by simpa [g,b,show l+u-(l+u-a+1)=a-1 by ring] using ha0
  have hgn : ¬ HasPair g l b B B := by
    rintro ⟨x,hxl,hxu,hx⟩
    have H := hx.elim id id
    refine hn ⟨l+u-(x+1),by dsimp [b] at hxu; omega,by omega,Or.inl ⟨H.2,?_⟩⟩
    simpa [g,show l+u-(x+1)+1=l+u-x by ring] using H.1
  have H := left_end_bound h hg hgno hgCC (a:=l) (b:=b) le_rfl
    (by dsimp [b]; omega) (by dsimp [b]; omega) hgb hgb1 hgn
  have he : (colPts g l b C).card=(colPts c a u C).card := by
    apply card_bij (fun i _=> l+u-i)
    · intro i hi
      obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hi
      exact mem_colPts.mpr ⟨by dsimp [b] at h2; omega,by omega,h3⟩
    · intros; omega
    · intro i hi
      obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hi
      exact ⟨l+u-i,mem_colPts.mpr ⟨by omega,by dsimp [b]; omega,
        by simpa [g,show l+u-(l+u-i)=i by ring] using h3⟩,by omega⟩
  rw [he] at H
  dsimp [b] at H
  omega

/-- A double dominant-neighbor color leaves at most (n+2)/6 occurrences
of the other nondominant color. -/
theorem dominant_double_small {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hno : ¬ HasPair c l u B C)
    (hBB : HasPair c l u B B) (hCC : ¬ HasPair c l u C C) :
    6*((colPts c l u C).card:ℤ)≤ u-l+3 := by
  let S := (Icc l (u-1)).filter (fun x=> c x=B ∧ c (x+1)=B)
  obtain ⟨i,hi,hi',hii⟩ := hBB
  have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,hii.elim id id⟩⟩
  let a := S.min' hs
  let b := S.max' hs
  have haS := S.min'_mem hs
  have hbS := S.max'_mem hs
  obtain ⟨haI,ha0,ha1⟩ := mem_filter.mp haS
  obtain ⟨hbI,hb0,hb1⟩ := mem_filter.mp hbS
  obtain ⟨hal,hau⟩ := mem_Icc.mp haI
  obtain ⟨hbl,hbu⟩ := mem_Icc.mp hbI
  have hab : a≤ b := S.min'_le b hbS
  have hleft : ¬ HasPair c l a B B := by
    rintro ⟨k,h1,h2,hk⟩
    have H : k∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,hk.elim id id⟩
    have hh := S.min'_le k H
    change a≤ k at hh
    omega
  have hright : ¬ HasPair c (b+1) u B B := by
    rintro ⟨k,h1,h2,hk⟩
    have H : k∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hk.elim id id⟩
    have hh := S.le_max' k H
    change k≤ b at hh
    omega
  have Hleft := left_end_bound h hr hno hCC (a:=l) (b:=a) le_rfl (by omega) hal ha0 ha1 hleft
  have Hright := right_end_bound h hr hno hCC (a:=b+1) (by omega) (by omega)
    (by simpa only [add_sub_cancel_right] using hb0) hb1 hright
  rw [colPts_split c l u a C ⟨hal,by omega⟩,Nat.cast_add]
  by_cases he : a=b
  · have Hright' : 6*((colPts c (a+1) u C).card:ℤ)≤u-(a+1)+2 := by
      rw [he]
      exact Hright
    omega
  · have Hinner := inner_bound hr h.2.2 hno hCC (a+1) b (by omega) (by omega) (by omega)
      (by simpa only [add_sub_cancel_right] using ha0) ha1 hb0 hb1
    rw [colPts_split c (a+1) u b C ⟨by omega,by omega⟩,Nat.cast_add]
    omega

end RainbowAmplification.AF
