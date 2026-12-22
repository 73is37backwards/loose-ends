module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

open scoped Pointwise

namespace InteriorBlocks

theorem symmetric_slope {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P L R : Finset G) (c : G) (hs : ∀ p ∈ P, c-p ∈ P) :
    ((P+P) ∪ (P+L)).card + ((P+P) ∪ (P+R)).card ≤
    2*((P-P) ∪ (P-L) ∪ (R-P)).card := by
  have h₁ : ((P+P) ∪ (P+L)).card ≤ ((P-P) ∪ (P-L) ∪ (R-P)).card := by
    apply Finset.card_le_card_of_injOn (fun x => c-x)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sub.mpr ⟨c-a, hs a ha, b, hb, by abel⟩))
      · rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_sub.mpr ⟨c-a, hs a ha, b, hb, by abel⟩))
    · intro x _ y _ h
      exact sub_right_inj.mp h
  have h₂ : ((P+P) ∪ (P+R)).card ≤ ((P-P) ∪ (P-L) ∪ (R-P)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x-c)
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sub.mpr ⟨a, ha, c-b, hs b hb, by abel⟩))
      · rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact Finset.mem_union_right _
          (Finset.mem_sub.mpr ⟨b, hb, c-a, hs a ha, by abel⟩)
    · intro x _ y _ h
      exact sub_left_inj.mp h
  omega


end InteriorBlocks
