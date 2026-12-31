module
public import problems.dense_cyclic_sums.lean.ReserveLift

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq C]

/-- At most one reserve edge is forbidden by each occupied output in either
of its two new positions. The original reserve has distinct labels. -/
theorem exists_good_switch (I : DenseInstance G C) (P : Finset G)
    (R U : Finset (Edge G C)) (F : Finset G) (x y : G)
    (hR : IsMatching R)
    (hl : ∀ a∈R,∀ b∈R,I.label a.1=I.label b.1→a=b)
    (hbig : U.card+2*F.card < (goodReserveEdges I P R x y).card) :
    ∃ e ∈ goodReserveEdges I P R x y, e∉U ∧ I.label e.1+y∉F ∧ x+e.2.1∉F := by
  let A := R.filter (fun e => I.label e.1+y∈F)
  let B := R.filter (fun e => x+e.2.1∈F)
  have ha : A.card≤F.card := by
    apply Finset.card_le_card_of_injOn (fun e:Edge G C => I.label e.1+y)
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he f hf h
      exact hl e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 (add_right_cancel h)
  have hb : B.card≤F.card := by
    apply Finset.card_le_card_of_injOn (fun e:Edge G C => x+e.2.1)
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he f hf h
      exact hR.injY e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 (add_left_cancel h)
  have hcard : (U∪A∪B).card≤U.card+2*F.card :=
    (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_union_le _ _) (le_refl _)).trans (by omega))
  by_contra hn
  push Not at hn
  have hh : goodReserveEdges I P R x y ⊆ U∪A∪B := by
    intro e he
    have hr := (Finset.mem_filter.mp he).1
    by_cases hU : e∈U
    · simp [hU]
    have h := hn e he hU
    by_cases hA : I.label e.1+y∈F
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hr,hA⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hr,h hA⟩))
  exact (not_le_of_gt hbig) ((Finset.card_le_card hh).trans hcard)

end DenseCyclicSums
