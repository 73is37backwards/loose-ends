module

public import problems.radnaasumberel_weighted_hull_areas.lean.LabelBase
public import problems.radnaasumberel_weighted_hull_areas.lean.LabelReduction

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]

private theorem bound_by_card (m:ℕ) (p:ι→P) (hm:(support p).card=m) :
    totalArea p≤(balanced (Fintype.card ι):ℝ)*labelHull p := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases h : (support p).card≤3
    · exact small_support_bound p h
    have hc : 3<(support p).card := by omega
    obtain ⟨q,hcard,harea,hobj⟩:=reduce_support p hc
    have hlt : (support q).card<m := by omega
    have hbound := ih _ hlt q rfl
    rw [harea] at hbound
    have hobj' : totalArea p≤totalArea q := by
      unfold totalArea
      exact div_le_div_of_nonneg_right hobj (by norm_num)
    exact hobj'.trans hbound

/-- Sharp upper bound for every finite labelled set in the plane, with duplicates allowed. -/
theorem triangle_area_sum_bound (p:ι→P) :
    totalArea p ≤ (balanced (Fintype.card ι):ℝ)*labelHull p :=
  bound_by_card _ p rfl

#print axioms triangle_area_sum_bound

end Radnaasumberel
