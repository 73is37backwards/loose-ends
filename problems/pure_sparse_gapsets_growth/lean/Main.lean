module

public import problems.pure_sparse_gapsets_growth.lean.Structural
public import problems.pure_sparse_gapsets_growth.lean.Stabilization
public import problems.pure_sparse_gapsets_growth.lean.OtherTail
public import problems.pure_sparse_gapsets_growth.lean.DominantAssembly
public import problems.pure_sparse_gapsets_growth.lean.SingletonExact
public import problems.pure_sparse_gapsets_growth.lean.Ratio
public import problems.pure_sparse_gapsets_growth.lean.Cumulative

@[expose] public section


open Finset Filter
open scoped Topology
namespace GapsetGrowth

lemma diagonal_remainder_bound (hstable : stableGapsetTheorem)
    (hs : ∀ w, (singletonParams w).card = singletonCoeff w) (w : ℕ) :
    |((gapsets (3*w) (2*w)).card:ℝ)-(singletonCoeff w:ℝ)| ≤ 22536*(50/21:ℝ)^w := by
  rw [card_diagonal_of_stable hstable,card_params_split,hs,Nat.cast_add,add_sub_cancel_left,
    abs_of_nonneg (by positivity)]
  exact other_card_bound w

/-- Assembly using the independently proved singleton count. -/
theorem diagonal_error_from_components (hstable : stableGapsetTheorem)
    (hs : ∀ w, (singletonParams w).card = singletonCoeff w) (w : ℕ) :
    |((gapsets (3*w) (2*w)).card:ℝ)-alpha^w/Real.sqrt 2|≤22538*(50/21:ℝ)^w := by
  have h := total_error_of_remainder_bound (fun n => (gapsets (3*n) (2*n)).card) 22536
    (by norm_num) (diagonal_remainder_bound hstable hs) w
  norm_num at h ⊢
  exact h

theorem diagonal_limit_from_components (hstable : stableGapsetTheorem)
    (hs : ∀ w, (singletonParams w).card = singletonCoeff w) :
    Tendsto (fun n => ((gapsets (3*n) (2*n)).card:ℝ)/alpha^n) atTop (𝓝 (1/Real.sqrt 2)) := by
  exact total_limit_of_remainder_bound (fun n => (gapsets (3*n) (2*n)).card) 22536
    (by norm_num) (diagonal_remainder_bound hstable hs)

end GapsetGrowth

namespace GapsetGrowth

/-- Exact error estimate for OEIS A348619, assuming solely the published
Almeida Filho–Bernardini stabilization theorem. -/
theorem gapset_growth_error (hstable : stableGapsetTheorem) (w : ℕ) :
    |((gapsets (3*w) (2*w)).card:ℝ)-alpha^w/Real.sqrt 2|≤22538*(50/21:ℝ)^w :=
  diagonal_error_from_components hstable singletonParams_card w

theorem gapset_growth_limit (hstable : stableGapsetTheorem) :
    Tendsto (fun n => ((gapsets (3*n) (2*n)).card:ℝ)/alpha^n) atTop (𝓝 (1/Real.sqrt 2)) :=
  diagonal_limit_from_components hstable singletonParams_card

theorem gapset_growth_ratio (hstable : stableGapsetTheorem) :
    Tendsto (fun n => ((gapsets (3*(n+1)) (2*(n+1))).card:ℝ) /
      (gapsets (3*n) (2*n)).card) atTop (𝓝 alpha) :=
  ratio_limit_of_normalized (fun n => (gapsets (3*n) (2*n)).card) (gapset_growth_limit hstable)

theorem gapset_growth_cumulative_ratio (hstable : stableGapsetTheorem) :
    Tendsto (fun n => (∑ i∈range (n+1),((gapsets (3*i) (2*i)).card:ℝ)) /
      (gapsets (3*n) (2*n)).card) atTop (𝓝 (1+1/Real.sqrt 2)) :=
  cumulative_ratio_of_error (fun n => (gapsets (3*n) (2*n)).card) 22538
    (by norm_num) (gapset_growth_limit hstable) (gapset_growth_error hstable)

/-- Unconditional wrappers, using the internally proved stabilization bijection. -/
theorem gapset_growth_error_proved (w : ℕ) :
    |((gapsets (3*w) (2*w)).card:ℝ)-alpha^w/Real.sqrt 2|≤22538*(50/21:ℝ)^w :=
  gapset_growth_error stableGapsetTheorem_proved w

theorem gapset_growth_limit_proved :
    Tendsto (fun n => ((gapsets (3*n) (2*n)).card:ℝ)/alpha^n) atTop (𝓝 (1/Real.sqrt 2)) :=
  gapset_growth_limit stableGapsetTheorem_proved

theorem gapset_growth_ratio_proved :
    Tendsto (fun n => ((gapsets (3*(n+1)) (2*(n+1))).card:ℝ) /
      (gapsets (3*n) (2*n)).card) atTop (𝓝 alpha) :=
  gapset_growth_ratio stableGapsetTheorem_proved

theorem gapset_growth_cumulative_ratio_proved :
    Tendsto (fun n => (∑ i∈range (n+1),((gapsets (3*i) (2*i)).card:ℝ)) /
      (gapsets (3*n) (2*n)).card) atTop (𝓝 (1+1/Real.sqrt 2)) :=
  gapset_growth_cumulative_ratio stableGapsetTheorem_proved

#print axioms gapset_growth_error
#print axioms gapset_growth_limit
#print axioms gapset_growth_ratio
#print axioms gapset_growth_cumulative_ratio
end GapsetGrowth
