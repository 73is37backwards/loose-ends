module

public import problems.oneill_spiro_matching.lean.count

/-! Counting estimates for the pivot star and small region. -/

@[expose] public section


open scoped BigOperators
namespace GeometricMatchingResidual
noncomputable section

def allSets (α : Type*) [Fintype α] [DecidableEq α] (r : Nat) : Finset (Finset α) :=
  Finset.univ.powersetCard r

variable {α : Type*} [Fintype α] [DecidableEq α]

def star (U : Finset α) (p : α) (r : Nat) : Finset (Finset α) :=
  (U.powersetCard r).filter (p ∈ ·)

omit [Fintype α] in
theorem star_card {U : Finset α} {p : α} {r : Nat} (hr : 0 < r) (hp : p ∈ U) :
    (star U p r).card = (U.card-1).choose (r-1) := by
  rw [← Finset.card_erase_of_mem hp,← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ => A.erase p) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAr,hpA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAU,hAc⟩ := Finset.mem_powersetCard.mp hAr
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,hAU (Finset.mem_erase.mp hx).2⟩
    · rw [Finset.card_erase_of_mem hpA,hAc]
  · intro A hA B hB he
    have hpa := (Finset.mem_filter.mp hA).2
    have hpb := (Finset.mem_filter.mp hB).2
    simpa [Finset.insert_erase hpa,Finset.insert_erase hpb] using congrArg (insert p) he
  · intro A hA
    obtain ⟨hAU,hAc⟩ := Finset.mem_powersetCard.mp hA
    have hn : p ∉ A := by intro hh; simpa using hAU hh
    refine ⟨insert p A,?_,Finset.erase_insert hn⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.mem_insert_self _ _⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hh
      · exact hp
      · exact (Finset.mem_erase.mp (hAU hh)).2
    · rw [Finset.card_insert_of_notMem hn,hAc]
      omega

def layer (P : Finset (Finset α)) (L : Finset α) (q : Nat) : Finset (Finset α) :=
  ((P ×ˢ (L.powersetCard q)).image (fun v => v.1 ∪ v.2))

omit [Fintype α] in
theorem mem_layer {P : Finset (Finset α)} {L : Finset α} {q : Nat} {A : Finset α} :
    A ∈ layer P L q ↔ ∃ U ∈ P, ∃ V ⊆ L, V.card = q ∧ U ∪ V = A := by
  simp only [layer,Finset.mem_image,Finset.mem_product,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨U,V⟩,⟨hU,hV,hq⟩,he⟩
    exact ⟨U,hU,V,hV,hq,he⟩
  · rintro ⟨U,hU,V,hV,hq,he⟩
    exact ⟨⟨U,V⟩,⟨hU,hV,hq⟩,he⟩

omit [Fintype α] in
theorem layer_card {P : Finset (Finset α)} {S L : Finset α} {q : Nat}
    (hd : Disjoint S L) (hp : ∀ U ∈ P, U ⊆ S) :
    (layer P L q).card = P.card * L.card.choose q := by
  unfold layer
  have hh : Set.InjOn (fun v : Finset α × Finset α => v.1 ∪ v.2)
      ↑(P ×ˢ L.powersetCard q) := by
    intro v hv w hw he
    obtain ⟨hvp,hvl⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hv)
    obtain ⟨hwp,hwl⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hw)
    have hvS := hp v.1 hvp
    have hwS := hp w.1 hwp
    have hvL := (Finset.mem_powersetCard.mp hvl).1
    have hwL := (Finset.mem_powersetCard.mp hwl).1
    apply Prod.ext
    · have h := congrArg (fun A : Finset α => A ∩ S) he
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hvS,
        Finset.inter_eq_left.mpr hwS, (Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hvL)),
        (Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hwL)),Finset.union_empty] at h
      exact h
    · have h := congrArg (fun A : Finset α => A ∩ L) he
      simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hvL,
        Finset.inter_eq_left.mpr hwL, (Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hvS)),
        (Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hwS)),Finset.empty_union] at h
      exact h
  rw [Finset.card_image_of_injOn hh,Finset.card_product,Finset.card_powersetCard]

omit [Fintype α] in
theorem layer_card_le {P : Finset (Finset α)} {L : Finset α} {q : Nat} :
    (layer P L q).card ≤ P.card * L.card.choose q := by
  unfold layer
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product,Finset.card_powersetCard])

theorem star_layer_lower {S : Finset α} {p : α} {H P : Finset (Finset α)} {r : Nat}
    (hr : 2 ≤ r) (hp : p ∈ S) (hpairs : ∀ U ∈ P, U ⊆ S.erase p)
    (hstar : ∀ A ∈ star Finset.univ p r, ¬ A ⊆ S → A ∈ H)
    (hlayer : layer P Sᶜ (r-2) ⊆ H) :
    ((Fintype.card α-1).choose (r-1) : ℤ) - ((S.card-1).choose (r-1) : ℤ) +
      (P.card : ℤ) * ((Fintype.card α-S.card).choose (r-2) : ℤ) ≤ H.card := by
  let I := star Finset.univ p r
  let J := star S p r
  let K := layer P Sᶜ (r-2)
  have hj : J ⊆ I := by
    intro A hA
    obtain ⟨hAr,hAp⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hAr).2⟩,hAp⟩
  have hu : I \ J ∪ K ⊆ H := by
    apply Finset.union_subset _ hlayer
    intro A hA
    obtain ⟨hI,hJ⟩ := Finset.mem_sdiff.mp hA
    apply hstar A hI
    intro hs
    obtain ⟨hAr,hAp⟩ := Finset.mem_filter.mp hI
    exact hJ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hs,(Finset.mem_powersetCard.mp hAr).2⟩,hAp⟩)
  have hd : Disjoint (I \ J) K := by
    refine Finset.disjoint_left.mpr ?_
    intro A hA hk
    have hpa := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hA).1).2
    obtain ⟨U,hU,V,hV,_,he⟩ := mem_layer.mp hk
    rw [← he,Finset.mem_union] at hpa
    rcases hpa with h | h
    · simpa using hpairs U hU h
    · exact (Finset.mem_compl.mp (hV h)) hp
  have hK : K.card = P.card * (Fintype.card α-S.card).choose (r-2) := by
    rw [layer_card (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h) (fun U hU => (hpairs U hU).trans (Finset.erase_subset _ _)),
      Finset.card_compl]
  have hl := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff,Finset.inter_eq_left.mpr hj,hK] at hl
  have hsI : I.card = (Fintype.card α-1).choose (r-1) := by simp [I,star_card (by omega : 0 < r)]
  have hsJ : J.card = (S.card-1).choose (r-1) := star_card (by omega) hp
  have hlZ : ((I.card-J.card+P.card*(Fintype.card α-S.card).choose (r-2) : Nat) : ℤ) ≤ H.card := by exact_mod_cast hl
  rw [Nat.cast_add,Nat.cast_sub (Finset.card_le_card hj),Nat.cast_mul,hsI,hsJ] at hlZ
  exact hlZ

theorem star_layer_upper {S : Finset α} {p : α} {H P : Finset (Finset α)} {r : Nat}
    (hr : 3 ≤ r) (hp : p ∈ S) (hpairs : ∀ U ∈ P, U ⊆ S.erase p)
    (hsize : ∀ A ∈ H, A.card = r)
    (hsmall : ∀ A ∈ H, p ∉ A → 2 ≤ (A ∩ S).card)
    (hpair : ∀ A ∈ H, p ∉ A → (A ∩ S).card = 2 → A ∩ S ∈ P) :
    H.card ≤ (Fintype.card α-1).choose (r-1) +
      P.card * (Fintype.card α-S.card).choose (r-2) +
      (S.card-1).choose 3 * (Fintype.card α).choose (r-3) := by
  classical
  let I := star Finset.univ p r
  let K := layer P Sᶜ (r-2)
  let J := layer ((S.erase p).powersetCard 3) Finset.univ (r-3)
  have hu : H ⊆ I ∪ K ∪ J := by
    intro A hA
    have hcA := hsize A hA
    by_cases hpa : p ∈ A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcA⟩,hpa⟩))))
    have hs := hsmall A hA hpa
    by_cases he : (A ∩ S).card = 2
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (mem_layer.mpr ?_))))
      refine ⟨A ∩ S,hpair A hA hpa he,A \ S,?_ ,?_ ,?_⟩
      · intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · rw [Finset.card_sdiff,Finset.inter_comm,he,hcA]
      · ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hl | hq
          · exact (Finset.mem_inter.mp hl).1
          · exact (Finset.mem_sdiff.mp hq).1
        · intro hx
          by_cases h : x ∈ S
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx,h⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    · have hthree : 3 ≤ (A ∩ S).card := by omega
      obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq hthree
      have hUA : U ⊆ A := hU.trans Finset.inter_subset_left
      refine Finset.mem_union.mpr (Or.inr (mem_layer.mpr ?_))
      refine ⟨U,Finset.mem_powersetCard.mpr ⟨?_,hUc⟩,A \ U,Finset.subset_univ _,?_,?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hpa (h ▸ hUA hx),(Finset.mem_inter.mp (hU hx)).2⟩
      · rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hUA,hUc,hcA]
      · exact Finset.union_sdiff_of_subset hUA
  have hI : I.card = (Fintype.card α-1).choose (r-1) := by simp [I,star_card (by omega : 0 < r)]
  have hK : K.card = P.card * (Fintype.card α-S.card).choose (r-2) := by
    rw [layer_card (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h) (fun U hU => (hpairs U hU).trans (Finset.erase_subset _ _)),
      Finset.card_compl]
  have hJ : J.card ≤ (S.card-1).choose 3 * (Fintype.card α).choose (r-3) := by
    have h := layer_card_le (P := (S.erase p).powersetCard 3) (L := Finset.univ) (q := r-3)
    simpa [J,Finset.card_powersetCard,Finset.card_erase_of_mem hp] using h
  have hIK := Finset.card_union_le I K
  have hIKJ := Finset.card_union_le (I ∪ K) J
  have hH := Finset.card_le_card hu
  omega

end
end GeometricMatchingResidual
