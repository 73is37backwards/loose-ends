module

public import problems.nathanson_linear_forms_comparison.lean.Extraction

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
local instance goodUnionAltDecidable (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 1500000

/-- Use one indexed family over a disjoint sum, avoiding nested existentials. -/
theorem three_family_good_alt {I J H T : Type*} [Fintype I] [Fintype J] [Fintype H]
    [Fintype T] [Nonempty T] (P : I→T→Prop) (Q : J→T→Prop) (R : H→T→Prop)
    (a b c : ℝ) (ha : ∀ i,prob (P i)≤a) (hb : ∀ j,prob (Q j)≤b)
    (hc : ∀ k,prob (R k)≤c)
    (hbudget : (Fintype.card I:ℝ)*a+(Fintype.card J:ℝ)*b+(Fintype.card H:ℝ)*c<1) :
    ∃ s,(∀ i,¬P i s) ∧ (∀ j,¬Q j s) ∧ (∀ k,¬R k s) := by
  let F : I ⊕ (J ⊕ H) → T → Prop := Sum.elim P (Sum.elim Q R)
  let C : I ⊕ (J ⊕ H) → ℝ := Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (fun _ => c))
  have hf : ∀ i, prob (F i) ≤ C i := by
    intro i
    rcases i with i | i
    · exact ha i
    · rcases i with i | i
      · exact hb i
      · exact hc i
  have hC : ∑ i, C i < 1 := by
    simp only [Fintype.sum_sum_type,C,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith
  have hF : ∑ i, prob (F i) < 1 := (sum_le_sum (fun i _ => hf i)).trans_lt hC
  obtain ⟨s,hs⟩ := @exists_no_failure T (I ⊕ (J ⊕ H)) _ _ _ F _ hF
  exact ⟨s,fun i => hs (Sum.inl i),fun j => hs (Sum.inr (Sum.inl j)),fun k => hs (Sum.inr (Sum.inr k))⟩

#print axioms three_family_good_alt
end
end NathansonComparison
