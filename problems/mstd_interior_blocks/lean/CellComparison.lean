module

public import problems.mstd_interior_blocks.lean.ExactSlopes
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace InteriorBlocks
open Finset
open scoped Pointwise

theorem reflection_mod (d c a b q : ℤ) (hq : q%d=(c-a)%d) :
    (c-(a+b)%d)%d=(q-b)%d := by
  have h₁ : (a+b)%d ≡ a+b [ZMOD d] := by simp [Int.ModEq]
  have h₂ : c-(a+b)%d ≡ c-(a+b) [ZMOD d] := h₁.sub_left c
  have h₃ : c-(a+b) ≡ q-b [ZMOD d] := by
    have hh : c-a ≡ q [ZMOD d] := hq.symm
    convert hh.sub_right b using 1; ring
  exact h₂.trans h₃

theorem minus_mem_pair (d : ℤ) (L P R : Finset ℤ) (i j : Tag)
    (hi : i ∈ tags L P R) (hj : j ∈ tags L P R) (t : ℤ)
    (ht : loS i-hiS j ≤ t ∧ t ≤ hiS i-loS j-1) :
    ((base i-base j)%d,t)∈minusCells d L P R := by
  exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
    mem_image.mpr ⟨t,mem_Icc.mpr ht,rfl⟩⟩

theorem reflection_pair (d c : ℤ) (L P R : Finset ℤ)
    (hs : ∀ a ∈ P, ∃ q ∈ P, q%d=(c-a)%d)
    (a : ℤ) (ha : a ∈ P) (j : Tag) (hj : j ∈ tags L P R)
    (t : ℤ) (ht : loS j ≤ t ∧ t ≤ hiS j) :
    ((c-(a+base j)%d)%d,-t)∈minusCells d L P R := by
  obtain ⟨q,hq,hqr⟩ := hs a ha
  have htag : Sum.inr (Sum.inl q) ∈ tags L P R := by simpa [tags] using hq
  have hcell := minus_mem_pair d L P R (.inr (.inl q)) j htag hj (-t)
    (by change 0-hiS j ≤ -t ∧ -t ≤ 1-loS j-1; omega)
  change ((q-base j)%d,-t)∈minusCells d L P R at hcell
  rw [reflection_mod d c a (base j) q hqr]
  exact hcell

theorem plus_cell_reflect (d c : ℤ) (L P R : Finset ℤ)
    (hs : ∀ a ∈ P, ∃ q ∈ P, q%d=(c-a)%d)
    (x : ℤ×ℤ) (hx : x∈plusCells d L P R) :
    ((c-x.1)%d,-x.2)∈minusCells d L P R := by
  obtain ⟨⟨i,j⟩,hij,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  rw [mem_Icc] at ht
  change loS i+loS j ≤ t ∧ t ≤ hiS i+hiS j-1 at ht
  rcases i with a|a|a
  · rcases j with b|b|b
    · simp [loS,hiS] at ht; omega
    · have hb : b ∈ P := by simpa [tags] using hj
      have hh := reflection_pair d c L P R hs b hb (.inl a) hi t
        (by simp [loS,hiS] at ht ⊢; omega)
      simpa [base,add_comm] using hh
    · simp [loS,hiS] at ht; omega
  · have ha : a ∈ P := by simpa [tags] using hi
    have hh := reflection_pair d c L P R hs a ha j hj t
      (by change 0+loS j ≤ t ∧ t ≤ 1+hiS j-1 at ht; omega)
    exact hh
  · rcases j with b|b|b
    · simp [loS,hiS] at ht; omega
    · have hb : b ∈ P := by simpa [tags] using hj
      have hh := reflection_pair d c L P R hs b hb (.inr (.inr a)) hi t
        (by simp [loS,hiS] at ht ⊢; omega)
      simpa [base,add_comm] using hh
    · simp [loS,hiS] at ht; omega

theorem plus_cell_bounds (d : ℤ) (hd : 0<d) (L P R : Finset ℤ)
    (x : ℤ×ℤ) (hx : x∈plusCells d L P R) : 0≤x.1∧x.1<d := by
  obtain ⟨ij,hij,hx⟩ := mem_biUnion.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  exact ⟨Int.emod_nonneg _ (ne_of_gt hd),Int.emod_lt_of_pos _ hd⟩

theorem symmetric_cell_card (d c : ℤ) (hd : 0<d) (L P R : Finset ℤ)
    (hs : ∀ a ∈ P, ∃ q ∈ P, q%d=(c-a)%d) :
    (plusCells d L P R).card ≤ (minusCells d L P R).card := by
  apply card_le_card_of_injOn (fun x : ℤ×ℤ => ((c-x.1)%d,-x.2))
  · intro x hx
    exact plus_cell_reflect d c L P R hs x hx
  · intro x hx y hy hxy
    have h₁ : (c-x.1)%d=(c-y.1)%d := congrArg Prod.fst hxy
    have h₂ : -x.2=-y.2 := congrArg Prod.snd hxy
    have hh : c-x.1 ≡ c-y.1 [ZMOD d] := h₁
    have hh' : c-(c-x.1) ≡ c-(c-y.1) [ZMOD d] := hh.sub_left c
    simp at hh'
    have hmod : x.1%d=y.1%d := hh'
    obtain ⟨hx0,hxd⟩ := plus_cell_bounds d hd L P R x hx
    obtain ⟨hy0,hyd⟩ := plus_cell_bounds d hd L P R y hy
    rw [Int.emod_eq_of_lt hx0 hxd,Int.emod_eq_of_lt hy0 hyd] at hmod
    exact Prod.ext hmod (by omega)

theorem slope_defect_symmetric (d c : ℤ) (hd : 0<d) (L P R : Finset ℤ)
    (hs : ∀ a ∈ P, ∃ q ∈ P, q%d=(c-a)%d)
    (hp : ∃ K : ℕ, ∀ n≥K, 0<((repeated d L P R n+repeated d L P R n).card:ℤ)-
      (repeated d L P R n-repeated d L P R n).card) :
    HasSlope 0 (fun n=>((repeated d L P R n+repeated d L P R n).card:ℤ)-
      (repeated d L P R n-repeated d L P R n).card) := by
  have h := slope_sub (plus_cell_slope d hd L P R) (minus_cell_slope d hd L P R)
  have hc : ((plusCells d L P R).card:ℤ) ≤ (minusCells d L P R).card := by
    exact_mod_cast symmetric_cell_card d c hd L P R hs
  have he : ((plusCells d L P R).card:ℤ)-(minusCells d L P R).card = 0 := by
    by_contra hn
    have hneg : ((plusCells d L P R).card:ℤ)-(minusCells d L P R).card < 0 := by omega
    have hs0 : HasSlope 0 (fun _ => 0) := slope_const 0
    obtain ⟨Q,hQ⟩ := slope_le h hs0 hneg
    obtain ⟨K,hK⟩ := hp
    exact (not_lt_of_ge (hQ (max Q K) (le_max_left _ _))) (hK (max Q K) (le_max_right _ _))
  rwa [he] at h

theorem small_pattern_symmetric (d : ℤ) (P : Finset ℤ) (h : P.card≤2) :
    ∃ c : ℤ, ∀ a ∈ P, ∃ q ∈ P, q%d=(c-a)%d := by
  rcases (show P.card=0 ∨ P.card=1 ∨ P.card=2 by omega) with h0|h1|h2
  · have he := Finset.card_eq_zero.mp h0
    subst P
    exact ⟨0,by simp⟩
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨x+x,?_⟩
    intro a ha
    have ha' := Finset.mem_singleton.mp ha
    subst a
    exact ⟨x,by simp,by congr 1; ring⟩
  · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp h2
    refine ⟨x+y,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨y,by simp,by congr 1; ring⟩
    · have ha' := Finset.mem_singleton.mp ha
      subst a
      exact ⟨x,by simp,by congr 1; ring⟩

theorem short_interior_eventually_constant (d : ℤ) (hd : 0<d) (L P R : Finset ℤ)
    (h : P.card≤2)
    (hp : ∃ K : ℕ, ∀ n≥K, 0<((repeated d L P R n+repeated d L P R n).card:ℤ)-
      (repeated d L P R n-repeated d L P R n).card) :
    ∃ b : ℤ, ∃ K : ℕ, ∀ n≥K, ((repeated d L P R n+repeated d L P R n).card:ℤ)-
      (repeated d L P R n-repeated d L P R n).card = b := by
  obtain ⟨c,hc⟩ := small_pattern_symmetric d P h
  obtain ⟨b,K,hK⟩ := slope_defect_symmetric d c hd L P R hc hp
  exact ⟨b,K,by simpa using hK⟩

end InteriorBlocks
