module
public import problems.erdos_0983.lean.growth.SurplusNumeric
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {α:Type*} [DecidableEq α]

def successSet (C:Finset ℕ) (F:ℕ→Finset α) (U:Finset α) : Finset ℕ :=
  C.filter (fun i=>F i⊆U)

def surplusCount (C:Finset ℕ) (F:ℕ→Finset α) (U:Finset α) : ℕ :=
  (successSet C F U).card-1

def firstSuccessPairs (C:Finset ℕ) (F:ℕ→Finset α) (U:Finset α) : Finset (ℕ×ℕ) :=
  (C×ˢ C).filter (fun ij=>ij.2 < ij.1 ∧ F ij.1⊆U ∧ F ij.2⊆U ∧
    ∀ z∈C,z < ij.2→¬F z⊆U)

theorem firstSuccessPairs_card (C:Finset ℕ) (F:ℕ→Finset α) (U:Finset α) :
    (firstSuccessPairs C F U).card=surplusCount C F U := by
  classical
  let S := successSet C F U
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj : j∈S := min'_mem S hS
    have hmin : ∀ i∈S,j ≤ i := fun i hi=>min'_le _ _ hi
    have E : firstSuccessPairs C F U = (S.erase j).image (fun i=>(i,j)) := by
      ext ij
      obtain ⟨i,k⟩ := ij
      simp only [firstSuccessPairs,mem_filter,mem_product,mem_image,mem_erase,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi,hk⟩,hki,hFi,hFk,hprev⟩
        have hks : k∈S := mem_filter.mpr ⟨hk,hFk⟩
        have his : i∈S := mem_filter.mpr ⟨hi,hFi⟩
        have hkj : k=j := by
          apply le_antisymm _ (hmin k hks)
          by_contra! h
          exact hprev j (mem_filter.mp hj).1 h (mem_filter.mp hj).2
        subst k
        exact ⟨i,⟨ne_of_gt hki,his⟩,rfl,rfl⟩
      · rintro ⟨a,⟨hne,ha⟩,rfl,rfl⟩
        obtain ⟨haC,haF⟩ := mem_filter.mp ha
        obtain ⟨hjC,hjF⟩ := mem_filter.mp hj
        refine ⟨⟨haC,hjC⟩,lt_of_le_of_ne (hmin a ha) (Ne.symm hne),haF,hjF,?_⟩
        intro z hz hlt hF
        exact (not_lt_of_ge (hmin z (mem_filter.mpr ⟨hz,hF⟩))) hlt
    rw [E,card_image_of_injective _ (fun a b h=>congrArg Prod.fst h),card_erase_of_mem hj]
    rfl
  · have hs : S=∅ := not_nonempty_iff_eq_empty.mp hS
    have HE : firstSuccessPairs C F U=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ij h
      obtain ⟨hh,_,hF,_,_⟩ := mem_filter.mp h
      have H : ij.1∈S := mem_filter.mpr ⟨(mem_product.mp hh).1,hF⟩
      rw [hs] at H
      exact notMem_empty _ H
    rw [HE,card_empty]
    unfold surplusCount
    change 0=S.card-1
    rw [hs]
    simp

theorem surplus_card_identity (C:Finset ℕ) (F:ℕ→Finset α) (U:Finset α) :
    ((surplusCount C F U:ℕ):ℝ)=((successSet C F U).card:ℝ)-1+
      (if ∀ i∈C,¬F i⊆U then 1 else 0) := by
  classical
  by_cases h : ∀ i∈C,¬F i⊆U
  · have hS : successSet C F U=∅ := filter_eq_empty_iff.mpr h
    rw [ite_eq_left h]; simp [surplusCount,hS]
  · push Not at h
    obtain ⟨i,hi,hF⟩ := h
    have hp : 1≤(successSet C F U).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hF⟩⟩
    rw [ite_eq_right (by exact fun H=>H i hi hF)]
    unfold surplusCount
    rw [Nat.cast_sub hp]
    norm_num

end Erdos983Intermediate.Growth
