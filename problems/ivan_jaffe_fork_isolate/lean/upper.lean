module

public import problems.ivan_jaffe_fork_isolate.lean.split

/-! The coatom construction giving the matching bound. -/

@[expose] public section


namespace VHat
open Finset
variable {α : Type*} [DecidableEq α]

def Coats (L H : Finset α) : Finset (Finset α) :=
  (H \ L).image (fun i => H.erase i)

def CoatFamily (L H : Finset α) : Finset (Finset α) :=
  insert L (insert H (Coats L H))

private theorem coat_mem {L H : Finset α} {i : α} (hi : i ∈ H) (hl : i ∉ L) :
    H.erase i ∈ Coats L H := mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,hl⟩,rfl⟩

private theorem coats_inj {L H : Finset α} :
    Set.InjOn (fun i => H.erase i) ↑(H \ L) := by
  intro i hi j hj hh
  by_contra hn
  have hjh := (mem_sdiff.mp hj).1
  have z : j ∈ H.erase i := mem_erase.mpr ⟨fun e => hn e.symm,hjh⟩
  change H.erase i = H.erase j at hh
  rw [hh] at z
  exact (mem_erase.mp z).1 rfl

private theorem coat_card (L H : Finset α) : (Coats L H).card = (H \ L).card :=
  card_image_of_injOn coats_inj

private theorem coat_bounds {L H : Finset α} (lh : L ⊆ H) {A : Finset α}
    (hA : A ∈ CoatFamily L H) :
    L ⊆ A ∧ A ⊆ H := by
  simp only [CoatFamily,mem_insert] at hA
  rcases hA with rfl | rfl | hc
  · exact ⟨Subset.rfl,lh⟩
  · exact ⟨lh,Subset.rfl⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact ⟨fun x hx => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hi).2 (e ▸ hx),lh hx⟩,erase_subset _ _⟩

private theorem coat_tier {L H : Finset α} {A : Finset α} (hA : A ∈ CoatFamily L H)
    (neL : A ≠ L) (neH : A ≠ H) : A.card = H.card-1 := by
  have hc : A ∈ Coats L H := by simpa [CoatFamily,neL,neH] using hA
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  exact card_erase_of_mem (mem_sdiff.mp hi).1

private theorem coat_free {L H : Finset α} (lh : L ⊆ H) : Free (CoatFamily L H) := by
  intro b hb p hp q hq z hz hf
  have hbL : b ≠ L := fun e => hf.2.2.2.1.2 (e ▸ (coat_bounds lh hz).1)
  have hbH : b ≠ H := fun e => hf.1.not_ge (e ▸ (coat_bounds lh hp).2)
  have hpL : p ≠ L := fun e => hf.1.not_ge (e ▸ (coat_bounds lh hb).1)
  have hpH : p ≠ H := fun e => hf.2.2.1.2 (e ▸ (coat_bounds lh hq).2)
  have cb := coat_tier hb hbL hbH
  have cp := coat_tier hp hpL hpH
  have hs := card_lt_card hf.1
  omega

private theorem erase_inc {H : Finset α} {i j : α} (hi : i ∈ H) (hj : j ∈ H) (hij : i ≠ j) :
    Inc (H.erase i) (H.erase j) := by
  exact ⟨fun h => (mem_erase.mp (h (mem_erase.mpr ⟨hij.symm,hj⟩))).1 rfl,
    fun h => (mem_erase.mp (h (mem_erase.mpr ⟨hij,hi⟩))).1 rfl⟩

private theorem coat_max {L H : Finset α} {X : Finset α}
    (hl : L ⊆ X) (hu : X ⊆ H) (hm : X ∉ CoatFamily L H) :
    ¬ Free (insert X (CoatFamily L H)) := by
  classical
  have nxL : X ≠ L := by intro e; exact hm (by simp [e,CoatFamily])
  have nxH : X ≠ H := by intro e; exact hm (by simp [e,CoatFamily])
  have hk : (X \ L).Nonempty := sdiff_nonempty.mpr (fun h => nxL (Subset.antisymm h hl))
  obtain ⟨k,hk⟩ := hk
  have sx : 2 ≤ (H \ X).card := by
    by_contra! h
    rcases Nat.eq_zero_or_pos ((H \ X).card) with hz | hp
    · exact nxH (Subset.antisymm hu (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)))
    · have h1 : (H \ X).card = 1 := by omega
      obtain ⟨i,hi⟩ := card_eq_one.mp h1
      have hi' : i ∈ H \ X := hi ▸ mem_singleton_self i
      obtain ⟨hiH,hiX⟩ := mem_sdiff.mp hi'
      have ee : X = H.erase i := by
        ext u; constructor
        · intro hx; exact mem_erase.mpr ⟨fun e => hiX (e ▸ hx),hu hx⟩
        · intro he
          obtain ⟨hn,hh⟩ := mem_erase.mp he
          by_contra hx
          have : u ∈ H \ X := mem_sdiff.mpr ⟨hh,hx⟩
          rw [hi,mem_singleton] at this
          exact hn this
      exact hm (by simp only [CoatFamily,mem_insert]; exact Or.inr (Or.inr
        (ee ▸ coat_mem (L := L) hiH (fun hz => hiX (hl hz)))))
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (H \ X).card)
  obtain ⟨hiH,hiX⟩ := mem_sdiff.mp hi
  obtain ⟨hjH,hjX⟩ := mem_sdiff.mp hj
  obtain ⟨hkX,hkL⟩ := mem_sdiff.mp hk
  have hki : k ≠ i := fun e => hiX (e ▸ hkX)
  have hkj : k ≠ j := fun e => hjX (e ▸ hkX)
  have kH := hu hkX
  have hxi : X < H.erase i := lt_of_le_of_ne
    (fun u hx => mem_erase.mpr ⟨fun e => hiX (e ▸ hx),hu hx⟩)
    (fun e => hm (by simp only [CoatFamily,mem_insert]; exact Or.inr (Or.inr
      (e ▸ coat_mem (L := L) hiH (fun hz => hiX (hl hz))))))
  have hxj : X < H.erase j := lt_of_le_of_ne
    (fun u hx => mem_erase.mpr ⟨fun e => hjX (e ▸ hx),hu hx⟩)
    (fun e => hm (by simp only [CoatFamily,mem_insert]; exact Or.inr (Or.inr
      (e ▸ coat_mem (L := L) hjH (fun hz => hjX (hl hz))))))
  have isolated : Inc (H.erase k) X :=
    ⟨fun h => hiX (h (mem_erase.mpr ⟨hki.symm,hiH⟩)),
     fun h => (mem_erase.mp (h hkX)).1 rfl⟩
  have CM (u : α) (hh : u ∈ H) (hn : u ∉ L) :
      H.erase u ∈ insert X (CoatFamily L H) :=
    mem_insert_of_mem (by simp only [CoatFamily,mem_insert]; exact Or.inr (Or.inr (coat_mem hh hn)))
  intro ff
  exact ff X (mem_insert_self _ _) (H.erase i) (CM i hiH (fun h => hiX (hl h)))
    (H.erase j) (CM j hjH (fun h => hjX (hl h))) (H.erase k) (CM k kH hkL)
    ⟨hxi,hxj,erase_inc hiH hjH hij,isolated,erase_inc kH hiH hki,erase_inc kH hjH hkj⟩

theorem coat_upper {L H : Finset α} (lh : L ≤ H) (hn : 2 ≤ H.card - L.card) :
    Sat L H (CoatFamily L H) ∧ (CoatFamily L H).card = H.card - L.card + 2 := by
  have nh : H ∉ Coats L H := by
    intro hh
    obtain ⟨i,hi,he⟩ := mem_image.mp hh
    exact (mem_erase.mp (he.symm ▸ (mem_sdiff.mp hi).1)).1 rfl
  have nl : L ∉ insert H (Coats L H) := by
    intro hh
    rcases mem_insert.mp hh with e | hc
    · rw [e,Nat.sub_self] at hn
      omega
    · obtain ⟨i,hi,he⟩ := mem_image.mp hc
      have h := card_erase_of_mem (mem_sdiff.mp hi).1
      rw [he] at h
      omega
  exact ⟨⟨fun _ => coat_bounds lh,coat_free lh,fun _ => coat_max⟩,by
    simp [CoatFamily,card_insert_of_notMem nl,card_insert_of_notMem nh,coat_card,card_sdiff_of_subset lh]⟩

end VHat
