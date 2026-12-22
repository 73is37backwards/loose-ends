module

public import problems.pure_sparse_gapsets_growth.lean.PositiveAll
public import problems.pure_sparse_gapsets_growth.lean.Negative

@[expose] public section


open Finset
namespace GapsetGrowth

noncomputable def negativeParams (w : ℕ) : Finset Param := by
  classical
  exact (params w).filter (fun p=>p.H.Nonempty)

theorem other_eq_split (w : ℕ) :
    otherParams w = negativeParams w ∪ positiveParams w := by
  classical
  ext p
  simp only [otherParams,negativeParams,positiveParams,mem_filter,mem_union]
  constructor
  · rintro ⟨hp,hq⟩
    by_cases h : p.H.Nonempty
    · exact Or.inl ⟨hp,h⟩
    · have hH := not_nonempty_iff_eq_empty.mp h
      have hv := (params_mem_iff.mp hp).2.2.2.1
      have hC := hv.2.2.2.1.resolve_left h
      have hcc : 0 < p.C.card := card_pos.mpr hC
      have hneq : p.C.card≠1 := fun hh=>hq ⟨hH,hh⟩
      exact Or.inr ⟨hp,hH,by omega⟩
  · rintro (⟨hp,hH⟩|⟨hp,hH,hC⟩)
    · exact ⟨hp,fun hh=>by simp [hh.1] at hH⟩
    · exact ⟨hp,fun hh=>by omega⟩

theorem other_split_disjoint (w : ℕ) :
    Disjoint (negativeParams w) (positiveParams w) := by
  classical
  rw [disjoint_left]
  intro p hp hq
  have hn := (mem_filter.mp hp).2
  have hh := (mem_filter.mp hq).2.1
  simp [hh] at hn

theorem negative_weight_bound (w : ℕ) :
    ∑ p ∈ negativeParams w, tailX^p.weight ≤ 20 := by
  classical
  exact negative_all_bound _ (fun p hp=>⟨(params_mem_iff.mp (mem_filter.mp hp).1).2.2.2.1,
    (mem_filter.mp hp).2⟩)

theorem other_weight_bound (w : ℕ) :
    ∑ p ∈ otherParams w, tailX^p.weight ≤ 22536 := by
  rw [other_eq_split,sum_union (other_split_disjoint w)]
  have h1 := negative_weight_bound w
  have h2 := positive_weight_bound w
  linarith

/-- All nondominant parameters contribute at most an exponentially smaller
number than the dominant (1+sqrt 2)^w scale. -/
theorem other_card_bound (w : ℕ) :
    ((otherParams w).card:ℝ) ≤ 22536*(50/21:ℝ)^w := by
  have h := other_weight_bound w
  have hconst : ∀ p∈otherParams w, p.weight=w := by
    intro p hp
    exact (params_mem_iff.mp (mem_filter.mp hp).1).2.2.2.2
  have heq : ∑ p ∈ otherParams w, tailX^p.weight = ((otherParams w).card:ℝ)*tailX^w := by
    calc
      _ = ∑ p ∈ otherParams w, tailX^w := by
        apply sum_congr rfl
        intro p hp
        rw [hconst p hp]
      _ = _ := by simp
  rw [heq] at h
  have hx : 0<tailX^w := pow_pos tailX_pos _
  apply (le_of_mul_le_mul_right ?_ hx)
  calc
    _ ≤ 22536 := h
    _ = 22536*(50/21:ℝ)^w*tailX^w := by
      rw [mul_assoc, ← mul_pow]
      norm_num [tailX]

#print axioms other_card_bound
end GapsetGrowth
