module

public import problems.pure_sparse_gapsets_growth.lean.Structural

@[expose] public section

namespace GapsetGrowth

/-! The finite-set form of the bijection of Almeida Filho and Bernardini,
arXiv:2106.13296v3, equation (1), Proposition 3.7 and Theorem 5.1.
The argument below uses the already proved bound on the tail after the last
maximum gap, without needing the depth partition. -/

private lemma mem_gapsets_stab {G : Finset ℕ} {g k : ℕ} :
    G ∈ gapsets g k ↔ IsGapset G ∧ G.card = g ∧ PureSparse G k := by
  classical
  unfold gapsets
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro z hz
    have := gap_le_double_card h.1 hz
    have hp : z ≠ 0 := fun e => h.1.1 (e ▸ hz)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma gap_pos_stab {G : Finset ℕ} (hG : IsGapset G) {z : ℕ}
    (hz : z ∈ G) : 0 < z := by
  by_contra hn
  have he : z = 0 := by omega
  exact hG.1 (he ▸ hz)

private lemma cut_lower_stab {G : Finset ℕ} (_hG : IsGapset G)
    {k l : ℕ} (hk : 1 < k) (hl : Consecutive G l (l+k)) :
    multiplicity G - 1 ≤ l := by
  by_contra hn
  have hm : l+1 < multiplicity G := by omega
  exact hl.2.2.2 (l+1) (mem_of_lt_multiplicity (by omega) hm) ⟨by omega, by omega⟩

private noncomputable def lastCut (G : Finset ℕ) (k : ℕ) : ℕ := by
  classical
  exact (G.filter (fun x => Consecutive G x (x+k))).sup id

private lemma lastCut_spec {G : Finset ℕ} {k : ℕ} (hk : MaxGap G k) :
    Consecutive G (lastCut G k) (lastCut G k+k) ∧
      ∀ x, Consecutive G x (x+k) → x ≤ lastCut G k := by
  classical
  unfold lastCut
  obtain ⟨l,hl,_⟩ := exists_last_maxGap hk
  let E := G.filter (fun x => Consecutive G x (x+k))
  have he : E.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl.1,hl⟩⟩
  refine ⟨(Finset.mem_filter.mp (sup_mem_nat he)).2,?_⟩
  intro x hx
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hx.1,hx⟩)

private lemma lastCut_eq {G : Finset ℕ} {k l : ℕ}
    (hl : Consecutive G l (l+k))
    (hmax : ∀ x, Consecutive G x (x+k) → x ≤ l) :
    lastCut G k = l := by
  classical
  unfold lastCut
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    exact hmax x (Finset.mem_filter.mp hx).2
  · exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hl.1,hl⟩)

private def expandMap (l z : ℕ) : ℕ := if z ≤ l then z+1 else z+2
private def expandAt (l : ℕ) (G : Finset ℕ) : Finset ℕ :=
  insert 1 (G.image (expandMap l))

private def shrinkMap (l z : ℕ) : ℕ := if z ≤ l then z-1 else z-2
private def shrinkAt (l : ℕ) (G : Finset ℕ) : Finset ℕ :=
  (G.erase 1).image (shrinkMap l)

private lemma expand_strict (l : ℕ) : StrictMono (expandMap l) := by
  intro x y h
  unfold expandMap
  split_ifs <;> omega

private lemma expand_mem {l z : ℕ} {G : Finset ℕ} (hz : z ∈ G) :
    expandMap l z ∈ expandAt l G :=
  Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨z,hz,rfl⟩))

private lemma expand_ge {l z : ℕ} : z+1 ≤ expandMap l z := by
  unfold expandMap
  split_ifs <;> omega

private lemma expand_card {G : Finset ℕ} (hG : IsGapset G) (l : ℕ) :
    (expandAt l G).card = G.card+1 := by
  unfold expandAt
  have hn : 1 ∉ G.image (expandMap l) := by
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have := gap_pos_stab hG hz
    have := expand_ge (l:=l) (z:=z)
    omega
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (expand_strict l).injective]

private lemma expand_pair {G : Finset ℕ} (hG : 0 ∉ G) (l : ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    Consecutive G a b ↔ Consecutive (expandAt l G) (expandMap l a) (expandMap l b) := by
  have hmono := expand_strict l
  constructor
  · intro h
    refine ⟨expand_mem h.1,expand_mem h.2.1,hmono h.2.2.1,?_⟩
    intro x hx hb
    rcases Finset.mem_insert.mp hx with he | hx
    · have hpos : a ≠ 0 := fun e => hG (e ▸ h.1)
      have := expand_ge (l:=l) (z:=a)
      omega
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact h.2.2.2 y hy ⟨hmono.lt_iff_lt.mp hb.1,hmono.lt_iff_lt.mp hb.2⟩
  · intro h
    have hm : ∀ x, 0 < x → expandMap l x ∈ expandAt l G → x ∈ G := by
      intro x hp hx
      rcases Finset.mem_insert.mp hx with he | hx
      · have := expand_ge (l:=l) (z:=x)
        omega
      · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hx
        exact (hmono.injective he) ▸ hy
    refine ⟨hm _ ha h.1,hm _ hb h.2.1,hmono.lt_iff_lt.mp h.2.2.1,?_⟩
    intro x hx hb
    exact h.2.2.2 (expandMap l x) (expand_mem hx) ⟨hmono hb.1,hmono hb.2⟩

private lemma crossing_pair {G : Finset ℕ} {l k a b : ℕ}
    (hl : Consecutive G l (l+k)) (h : Consecutive G a b)
    (ha : a ≤ l) (hb : l < b) : a = l ∧ b = l+k := by
  have hae : a = l := by
    by_contra hn
    exact h.2.2.2 l hl.1 ⟨by omega,hb⟩
  subst a
  constructor
  · rfl
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hl.2.2.2 b h.2.1 ⟨hb,hlt⟩
    · exact h.2.2.2 (l+k) hl.2.1 ⟨hl.2.2.1,hgt⟩

private lemma expand_max {G : Finset ℕ} (hG : IsGapset G) {k l : ℕ}
    (hk : MaxGap G k) (hk2 : 1 < k) (hl : Consecutive G l (l+k)) :
    MaxGap (expandAt l G) (k+1) := by
  have ha := gap_pos_stab hG hl.1
  have hb := gap_pos_stab hG hl.2.1
  have hpair := (expand_pair hG.1 l ha hb).mp hl
  have hm := maxGap_multiplicity hG hk
  have h1 : 1 ∈ G := mem_of_lt_multiplicity (by omega) (by omega)
  have h2 : 2 ∈ expandAt l G := by
    have hh := expand_mem (l:=l) h1
    simpa [expandMap, show 1 ≤ l by omega] using hh
  refine ⟨⟨expandMap l l,expandMap l (l+k), hpair, ?_⟩,?_⟩
  · simp [expandMap, show ¬ l+k ≤ l by omega] ; omega
  · intro a b h
    rcases Finset.mem_insert.mp h.1 with h1a | ham
    · have : b ≤ 2 := by
        by_contra hn
        exact h.2.2.2 2 h2 ⟨by omega,by omega⟩
      omega
    · rcases Finset.mem_insert.mp h.2.1 with h1b | hbm
      · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp ham
        have := gap_pos_stab hG hx
        have := expand_ge (l:=l) (z:=x)
        have := h.2.2.1
        omega
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ham
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hbm
        have hc := (expand_pair hG.1 l (gap_pos_stab hG hx) (gap_pos_stab hG hy)).mpr h
        have hdist := hk.2 x y hc
        unfold expandMap
        split_ifs <;> omega

private lemma expand_gapset {G : Finset ℕ} (hG : IsGapset G) {k l : ℕ}
    (hk : MaxGap G k) (hk2 : 1 < k) (hgen : 2*G.card ≤ 3*k)
    (hl : Consecutive G l (l+k))
    (hlast : ∀ x, Consecutive G x (x+k) → x ≤ l) :
    IsGapset (expandAt l G) := by
  have hm := maxGap_multiplicity hG hk
  have hlow := cut_lower_stab hG hk2 hl
  have htop : l ≤ 2*multiplicity G-1 := by
    have := gap_le_double_card hG hl.2.1
    omega
  have htail := last_gap_bound hG hk hl hlast
  have hinit : ∀ z, 0 < z → z ≤ multiplicity G → z ∈ expandAt l G := by
    intro z hp hz
    by_cases he : z = 1
    · simp [expandAt,he]
    · have hp' : 0 < z-1 := by omega
      have hh := expand_mem (l:=l) (mem_of_lt_multiplicity (G:=G) hp' (by omega))
      have he' : expandMap l (z-1) = z := by
        simp [expandMap,show z-1 ≤ l by omega] ; omega
      rw [he'] at hh
      exact hh
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with he | h
    · omega
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      have := expand_ge (l:=l) (z:=z)
      omega
  · intro x y hx hy h
    by_cases hxm : x ≤ multiplicity G
    · exact Or.inl (hinit x hx hxm)
    by_cases hym : y ≤ multiplicity G
    · exact Or.inr (hinit y hy hym)
    rcases Finset.mem_insert.mp h with he | hh
    · omega
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hh
      have hbound := htail z hz
      unfold expandMap at he
      split_ifs at he with hzl
      · omega
      · have hs : (x-1)+(y-1)=z := by omega
        have hsplit := hG.2 (x-1) (y-1) (by omega) (by omega) (by rw [hs]; exact hz)
        rcases hsplit with hx' | hy'
        · left
          have hh := expand_mem (l:=l) hx'
          have he' : expandMap l (x-1)=x := by
            simp [expandMap, show x-1 ≤ l by omega] ; omega
          simpa [he'] using hh
        · right
          have hh := expand_mem (l:=l) hy'
          have he' : expandMap l (y-1)=y := by
            simp [expandMap, show y-1 ≤ l by omega] ; omega
          simpa [he'] using hh

-- For the unique big gap in the expanded target, compression is the
-- exact inverse of expansion (on the noninitial points).
private lemma expand_shrink_point {H : Finset ℕ} {L K z : ℕ}
    (hH : IsGapset H) (hK : 2 < K) (hL : 1 < L)
    (hl : Consecutive H L (L+K)) (hz : z ∈ H.erase 1) :
    0 < shrinkMap L z ∧ expandMap (L-1) (shrinkMap L z) = z := by
  have hp := gap_pos_stab hH (Finset.mem_erase.mp hz).2
  have hn := (Finset.mem_erase.mp hz).1
  have htail : L < z → L+K ≤ z := by
    intro hh
    by_contra hlt
    exact hl.2.2.2 z (Finset.mem_erase.mp hz).2 ⟨hh,by omega⟩
  unfold shrinkMap
  split_ifs with he
  · refine ⟨by omega,?_⟩
    simp [expandMap,show z-1 ≤ L-1 by omega] ; omega
  · have := htail (by omega)
    refine ⟨by omega,?_⟩
    simp [expandMap, show ¬ z-2 ≤ L-1 by omega] ; omega

private lemma inverse_expansion {H : Finset ℕ} {L K : ℕ}
    (hH : IsGapset H) (hK : 2 < K) (hL : 1 < L)
    (h1 : 1 ∈ H) (hl : Consecutive H L (L+K)) :
    expandAt (L-1) (shrinkAt L H) = H := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_insert.mp hz with he | hz
    · simpa [he] using h1
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      rw [(expand_shrink_point hH hK hL hl ht).2]
      exact (Finset.mem_erase.mp ht).2
  · intro hz
    by_cases he : z = 1
    · simp [expandAt,he]
    · have ht := Finset.mem_erase.mpr ⟨he,hz⟩
      have hh : shrinkMap L z ∈ shrinkAt L H := Finset.mem_image.mpr ⟨z,ht,rfl⟩
      have := expand_mem (l:=L-1) hh
      rwa [(expand_shrink_point hH hK hL hl ht).2] at this

private lemma shrink_gapset {H : Finset ℕ} {L K : ℕ}
    (hH : IsGapset H) (hK : 2 < K) (hL : 1 < L)
    (hk : MaxGap H K) (hl : Consecutive H L (L+K))
    (hlast : ∀ x, Consecutive H x (x+K) → x ≤ L)
    (hgen : 2*H.card ≤ 3*K-1) :
    IsGapset (shrinkAt L H) := by
  have hm := maxGap_multiplicity hH hk
  have hlower := cut_lower_stab hH (by omega : 1<K) hl
  have htop : L ≤ 2*multiplicity H-2 := by
    have := gap_le_double_card hH hl.2.1
    omega
  have ht := last_gap_bound hH hk hl hlast
  have hinit : ∀ z, 0 < z → z ≤ multiplicity H-2 → z ∈ shrinkAt L H := by
    intro z hz hzm
    have hh : z+1 ∈ H := mem_of_lt_multiplicity (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨z+1,Finset.mem_erase.mpr ⟨by omega,hh⟩,by
      simp [shrinkMap,show z+1 ≤ L by omega]⟩
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have := (expand_shrink_point hH hK hL hl hz).1
    omega
  · intro x y hx hy h
    by_cases hxm : x ≤ multiplicity H-2
    · exact Or.inl (hinit x hx hxm)
    by_cases hym : y ≤ multiplicity H-2
    · exact Or.inr (hinit y hy hym)
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    have hb := ht z (Finset.mem_erase.mp hz).2
    unfold shrinkMap at he
    split_ifs at he with hzl
    · omega
    · have hpos := gap_pos_stab hH (Finset.mem_erase.mp hz).2
      have hgap : L+K ≤ z := by
        by_contra hh
        exact hl.2.2.2 z (Finset.mem_erase.mp hz).2 ⟨by omega,by omega⟩
      have hs : (x+1)+(y+1)=z := by omega
      rcases hH.2 (x+1) (y+1) (by omega) (by omega)
          (by rw [hs]; exact (Finset.mem_erase.mp hz).2) with hx' | hy'
      · left
        exact Finset.mem_image.mpr ⟨x+1,Finset.mem_erase.mpr ⟨by omega,hx'⟩,by
          simp [shrinkMap,show x+1 ≤ L by omega]⟩
      · right
        exact Finset.mem_image.mpr ⟨y+1,Finset.mem_erase.mpr ⟨by omega,hy'⟩,by
          simp [shrinkMap,show y+1 ≤ L by omega]⟩

private lemma shrink_max {H : Finset ℕ} {L K : ℕ}
    (hH : IsGapset H) (hK : 2 < K) (hL : 1 < L)
    (hk : MaxGap H K) (hl : Consecutive H L (L+K))
    (hlast : ∀ x, Consecutive H x (x+K) → x ≤ L)
    (hgen : 2*H.card ≤ 3*K-1) :
    MaxGap (shrinkAt L H) (K-1) ∧
      Consecutive (shrinkAt L H) (L-1) (L-1+(K-1)) ∧
      ∀ x, Consecutive (shrinkAt L H) x (x+(K-1)) → x ≤ L-1 := by
  let D := shrinkAt L H
  have hm := maxGap_multiplicity hH hk
  have hmcard := multiplicity_le_card hH hk (by omega)
  have h1 : 1 ∈ H := mem_of_lt_multiplicity (by omega) (by omega)
  have he := inverse_expansion hH hK hL h1 hl
  have hd := shrink_gapset hH hK hL hk hl hlast hgen
  have hunique : ∀ a, Consecutive H a (a+K) → a = L := by
    intro a ha
    have hal := hlast a ha
    by_contra hn
    have hae : a+K ≤ L := by
      by_contra h
      exact ha.2.2.2 L hl.1 ⟨by omega,by omega⟩
    have := cut_lower_stab hH (by omega : 1<K) ha
    have := gap_le_double_card hH hl.2.1
    omega
  have hpair : Consecutive D (L-1) (L-1+(K-1)) := by
    apply (expand_pair hd.1 (L-1) (by omega) (by omega)).mpr
    rw [he]
    have hleft : expandMap (L-1) (L-1) = L := by simp [expandMap]; omega
    have hright : expandMap (L-1) (L-1+(K-1)) = L+K := by
      simp [expandMap,show ¬ L-1+(K-1) ≤ L-1 by omega] ; omega
    rw [hleft,hright]
    exact hl
  have hpull : ∀ a b, Consecutive D a b →
      Consecutive H (expandMap (L-1) a) (expandMap (L-1) b) := by
    intro a b h
    have hh := (expand_pair hd.1 (L-1) (gap_pos_stab hd h.1)
      (gap_pos_stab hd h.2.1)).mp h
    rwa [he] at hh
  refine ⟨⟨⟨L-1,L-1+(K-1),hpair,rfl⟩,?_⟩,hpair,?_⟩
  · intro a b h
    have hh := hpull a b h
    have hmax := hk.2 _ _ hh
    by_contra hn
    have hab := h.2.2.1
    have eq : expandMap (L-1) b = expandMap (L-1) a + K := by
      unfold expandMap at hmax ⊢
      split_ifs at hmax ⊢ <;> omega
    rw [eq] at hh
    have hu := hunique _ hh
    unfold expandMap at hu hmax eq
    split_ifs at hu hmax eq <;> omega
  · intro a ha
    by_contra hn
    have hp := hpull _ _ ha
    have htail := last_gap_bound hH hk hl hlast _ hp.2.1
    have : L < expandMap (L-1) a := by
      simp [expandMap, show ¬ a ≤ L-1 by omega] ; omega
    have hstart : L+K ≤ expandMap (L-1) a := by
      by_contra hh
      exact hl.2.2.2 _ hp.1 ⟨this,by omega⟩
    unfold expandMap at htail hstart
    split_ifs at htail hstart <;> omega

private noncomputable def stabForward (k : ℕ) (G : Finset ℕ) : Finset ℕ :=
  expandAt (lastCut G k) G

private lemma stab_forward_mem {g k : ℕ} (hg : 2 ≤ g) (hk : 2 ≤ k)
    (h : 2*g ≤ 3*k) {G : Finset ℕ} (hG : G ∈ gapsets g k) :
    stabForward k G ∈ gapsets (g+1) (k+1) := by
  have ⟨hgap,hcard,hpure⟩ := mem_gapsets_stab.mp hG
  have hm : MaxGap G k := by simpa [PureSparse,hcard,show g ≠ 0 by omega,show g ≠ 1 by omega] using hpure
  have hs := lastCut_spec hm
  have hc := expand_card hgap (lastCut G k)
  have hnew := expand_max hgap hm (by omega) hs.1
  refine mem_gapsets_stab.mpr ⟨expand_gapset hgap hm (by omega) (by omega) hs.1 hs.2,by simpa [stabForward,hcard] using hc,?_⟩
  unfold stabForward PureSparse
  rw [hc,hcard]
  split_ifs <;> omega

private lemma stab_forward_inj {g k : ℕ} (hg : 2 ≤ g) (hk : 2 ≤ k) :
    Set.InjOn (stabForward k) (↑(gapsets g k) : Set (Finset ℕ)) := by
  intro G hG H hH he
  have recover : ∀ (T : Finset ℕ), T ∈ gapsets g k →
      shrinkAt (lastCut (stabForward k T) (k+1)) (stabForward k T) = T := by
    intro T hT
    have ⟨ht,hc,hp⟩ := mem_gapsets_stab.mp hT
    have hm : MaxGap T k := by simpa [PureSparse,hc,show g ≠ 0 by omega,show g ≠ 1 by omega] using hp
    let l := lastCut T k
    have hl := (lastCut_spec hm).1
    have hpos := gap_pos_stab ht hl.1
    have hbig := (expand_pair ht.1 l hpos (gap_pos_stab ht hl.2.1)).mp hl
    have hleft : expandMap l l = l+1 := by simp [expandMap]
    have hright : expandMap l (l+k)=l+1+(k+1) := by
      simp [expandMap,show ¬ l+k≤l by omega] ; omega
    rw [hleft,hright] at hbig
    have hlast : ∀ x, Consecutive (expandAt l T) x (x+(k+1)) → x ≤ l+1 := by
      intro x hx
      by_contra hn
      rcases Finset.mem_insert.mp hx.1 with he | hh
      · omega
      · obtain ⟨a,ha,hae⟩ := Finset.mem_image.mp hh
        rcases Finset.mem_insert.mp hx.2.1 with he | hh'
        · omega
        · obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hh'
          have hpair := (expand_pair ht.1 l (gap_pos_stab ht ha) (gap_pos_stab ht hb)).mpr
            (by simpa only [hae,hbe] using hx)
          have hmax := hm.2 _ _ hpair
          unfold expandMap at hae hbe
          split_ifs at hae hbe <;> omega
    have hcut := lastCut_eq hbig hlast
    change shrinkAt (lastCut (expandAt l T) (k+1)) (expandAt l T) = T
    rw [hcut]
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hz
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hx).2 with he | hh
      · exact False.elim ((Finset.mem_erase.mp hx).1 he)
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
        have hvpos := gap_pos_stab ht hv
        have hs : shrinkMap (l+1) (expandMap l v) = v := by
          unfold expandMap shrinkMap
          split_ifs <;> omega
        rw [hs] at hxe
        simpa [← hxe] using hv
    · intro hz
      have hp := gap_pos_stab ht hz
      refine Finset.mem_image.mpr ⟨expandMap l z,Finset.mem_erase.mpr ⟨?_,expand_mem hz⟩,?_⟩
      · have := expand_ge (l:=l) (z:=z)
        omega
      · unfold expandMap shrinkMap
        split_ifs <;> omega
  have a := recover G hG
  have b := recover H hH
  rw [he] at a
  exact a.symm.trans b

private lemma stab_forward_surj {g k : ℕ} (hg : 2 ≤ g) (hk : 2 ≤ k)
    (h : 2*g ≤ 3*k) {H : Finset ℕ} (hh : H ∈ gapsets (g+1) (k+1)) :
    ∃ G ∈ gapsets g k, stabForward k G = H := by
  have ⟨hH,hc,hp⟩ := mem_gapsets_stab.mp hh
  have hm : MaxGap H (k+1) := by
    simpa [PureSparse,hc,show g ≠ 0 by omega] using hp
  let L := lastCut H (k+1)
  have hl := (lastCut_spec hm).1
  have hlast := (lastCut_spec hm).2
  have hM := maxGap_multiplicity hH hm
  have hlow := cut_lower_stab hH (by omega : 1<k+1) hl
  have hL : 1<L := by omega
  have h1 : 1∈H := mem_of_lt_multiplicity (by omega) (by omega)
  let G := shrinkAt L H
  have hd := shrink_gapset hH (by omega : 2<k+1) hL hm hl hlast (by omega)
  have he := inverse_expansion hH (by omega : 2<k+1) hL h1 hl
  have hgcard : G.card=g := by
    change (shrinkAt L H).card = g
    have ht := expand_card hd (L-1)
    rw [he,hc] at ht
    omega
  obtain ⟨hmax,hpair,hglast⟩ := shrink_max hH (by omega : 2<k+1) hL hm hl hlast (by omega)
  simp only [Nat.add_sub_cancel] at hmax hpair hglast
  have hcut := lastCut_eq hpair hglast
  refine ⟨G,mem_gapsets_stab.mpr ⟨hd,hgcard,?_⟩,?_⟩
  · simpa [PureSparse,hgcard,show g ≠ 0 by omega,show g ≠ 1 by omega] using hmax
  · unfold stabForward
    rw [hcut]
    exact he

-- Small-genus conventions. These proofs do not decide an unbounded
-- quantified gapset predicate by computation.
private lemma gapsets_zero_zero : gapsets 0 0 = {∅} := by
  classical
  ext G
  rw [mem_gapsets_stab,Finset.mem_singleton]
  constructor
  · intro h
    exact Finset.card_eq_zero.mp h.2.1
  · intro h
    subst G
    simp [IsGapset,PureSparse]

private lemma gapsets_one_one : gapsets 1 1 = {{1}} := by
  classical
  ext G
  rw [mem_gapsets_stab,Finset.mem_singleton]
  constructor
  · intro h
    have hs : G ⊆ {1} := by
      intro z hz
      have := gap_le_double_card h.1 hz
      have := gap_pos_stab h.1 hz
      simp only [Finset.mem_singleton]
      omega
    exact Finset.eq_of_subset_of_card_le hs (by simpa using h.2.1.symm.le)
  · intro h
    subst G
    refine ⟨⟨by simp,?_⟩,by simp,by simp [PureSparse]⟩
    intro x y hx hy h
    simp only [Finset.mem_singleton] at h
    omega

private lemma gapsets_two_two : gapsets 2 2 = {{1,3}} := by
  classical
  ext G
  rw [mem_gapsets_stab,Finset.mem_singleton]
  constructor
  · intro h
    have hm : MaxGap G 2 := by simpa [PureSparse,h.2.1] using h.2.2
    obtain ⟨a,b,hp,he⟩ := hm.1
    have := gap_le_double_card h.1 hp.2.1
    have := gap_pos_stab h.1 hp.1
    have ha : a=1 := by omega
    have hb : b=3 := by omega
    have hs : {1,3} ⊆ G := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simpa [ha] using hp.1
      · simpa [hb] using hp.2.1
    exact (Finset.eq_of_subset_of_card_le hs (by simp [h.2.1])).symm
  · intro h
    subst G
    have hc : ({1,3} : Finset ℕ).card=2 := by decide
    refine ⟨⟨by decide,?_⟩,hc,?_⟩
    · intro x y hx hy h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      omega
    · rw [PureSparse,hc]
      simp only [show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, ite_false]
      refine ⟨⟨1,3,⟨by simp,by simp,by decide,?_⟩,rfl⟩,?_⟩
      · intro x hx hh
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        omega
      · intro a b h
        have ha := h.1
        have hb := h.2.1
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
        omega

theorem stableGapsetTheorem_proved : stableGapsetTheorem := by
  classical
  intro g k h
  by_cases hg : 2 ≤ g
  · have hk : 2 ≤ k := by omega
    apply Finset.card_bij (fun G _ => stabForward k G)
    · intro G hG
      exact stab_forward_mem hg hk h hG
    · intro G hG H hH he
      exact stab_forward_inj hg hk hG hH he
    · intro H hh
      obtain ⟨G,hG,he⟩ := stab_forward_surj hg hk h hh
      exact ⟨G,hG,he⟩
  · have hcases : g=0 ∨ g=1 := by omega
    rcases hcases with rfl | rfl
    · by_cases hk : k=0
      · subst k
        rw [gapsets_zero_zero,gapsets_one_one]
        simp
      · have hleft : gapsets 0 k = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro G hG
          have ⟨_,hc,hp⟩ := mem_gapsets_stab.mp hG
          simp [PureSparse,hc,hk] at hp
        have hright : gapsets 1 (k+1) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro G hG
          have ⟨_,hc,hp⟩ := mem_gapsets_stab.mp hG
          simp [PureSparse,hc] at hp
          omega
        rw [hleft,hright]
    · by_cases hk : k=1
      · subst k
        rw [gapsets_one_one,gapsets_two_two]
        simp
      · have hk2 : 2≤k := by omega
        have hleft : gapsets 1 k = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro G hG
          have ⟨_,hc,hp⟩ := mem_gapsets_stab.mp hG
          simp [PureSparse,hc,hk] at hp
        have hright : gapsets 2 (k+1) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro G hG
          have ⟨ht,hc,hp⟩ := mem_gapsets_stab.mp hG
          have hm : MaxGap G (k+1) := by simpa [PureSparse,hc] using hp
          have hM := maxGap_multiplicity ht hm
          have hMc := multiplicity_le_card ht hm (by omega)
          omega
        rw [hleft,hright]

end GapsetGrowth
