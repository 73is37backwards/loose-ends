module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

open Finset Function
namespace DenseBinary
noncomputable section

/-- A family with separately injective endpoint maps has a matching of size
at least a fourth of its cardinality. Loops are allowed, and count as a
single vertex. This applies also after reflecting either endpoint map. -/
theorem matching_four {I X : Type*} [DecidableEq I] [DecidableEq X]
    (a b : I→X) (ha : Injective a) (hb : Injective b) (S : Finset I) (r : ℕ)
    (hS : 4*r≤S.card) : ∃ T : Finset I, T⊆S ∧ T.card=r ∧
      ∀ i∈T, ∀ j∈T, i≠j → Disjoint ({a i,b i} : Finset X) {a j,b j} := by
  classical
  induction r generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ r ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := hne
    let C₁ := S.filter fun j => a j=a i
    let C₂ := S.filter fun j => a j=b i
    let C₃ := S.filter fun j => b j=a i
    let C₄ := S.filter fun j => b j=b i
    let C := (C₁∪C₂)∪(C₃∪C₄)
    have hcount {f : I→X} (hf : Injective f) (x : X) : (S.filter fun j => f j=x).card≤1 := by
      apply card_le_one.mpr
      intro j hj l hl
      exact hf ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm)
    have hC : C.card≤4 := by
      have H1 := hcount ha (a i)
      have H2 := hcount ha (b i)
      have H3 := hcount hb (a i)
      have H4 := hcount hb (b i)
      have H5 := card_union_le C₁ C₂
      have H6 := card_union_le C₃ C₄
      have H7 := card_union_le (C₁∪C₂) (C₃∪C₄)
      change C₁.card≤1 at H1
      change C₂.card≤1 at H2
      change C₃.card≤1 at H3
      change C₄.card≤1 at H4
      change ((C₁∪C₂)∪(C₃∪C₄)).card≤4
      omega
    have hiC : i∈C := by simp [C,C₁,hi]
    have hrem : 4*r≤(S\C).card := by
      have H := card_le_card_sdiff_add_card (s:=S) (t:=C)
      omega
    obtain ⟨T,hT,hTr,hTd⟩ := ih (S\C) hrem
    have hinT : i∉T := fun hx => (mem_sdiff.mp (hT hx)).2 hiC
    refine ⟨insert i T,?_ ,?_ ,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hi
      · exact (mem_sdiff.mp (hT hj)).1
    · rw [card_insert_of_notMem hinT,hTr]
    · have hD : ∀ j∈T,Disjoint ({a i,b i}:Finset X) {a j,b j} := by
        intro j hj
        obtain ⟨hjS,hjC⟩ := mem_sdiff.mp (hT hj)
        have h1 : a j≠a i := by intro h; exact hjC (by simp [C,C₁,hjS,h])
        have h2 : a j≠b i := by intro h; exact hjC (by simp [C,C₂,hjS,h])
        have h3 : b j≠a i := by intro h; exact hjC (by simp [C,C₃,hjS,h])
        have h4 : b j≠b i := by intro h; exact hjC (by simp [C,C₄,hjS,h])
        apply disjoint_left.mpr
        intro x hx hx'
        simp only [mem_insert,mem_singleton] at hx hx'
        rcases hx with rfl | rfl <;> rcases hx' with h|h <;> first | exact h1 h.symm | exact h2 h.symm | exact h3 h.symm | exact h4 h.symm
      intro j hj k hk hjk
      rcases mem_insert.mp hj with hji | hjT
      · subst j
        rcases mem_insert.mp hk with hki | hkT
        · exact (hjk hki.symm).elim
        · exact hD k hkT
      · rcases mem_insert.mp hk with hki | hkT
        · subst k
          exact (hD j hjT).symm
        · exact hTd j hjT k hkT hjk

#print axioms matching_four
end
end DenseBinary
