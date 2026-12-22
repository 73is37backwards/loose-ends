module

public import problems.pure_sparse_gapsets_growth.lean.DominantAsymptotic

@[expose] public section

open Real Filter
open scoped Topology
namespace GapsetGrowth

theorem ratio_limit_of_normalized (g : ℕ → ℝ)
    (h : Tendsto (fun n => g n / alpha^n) atTop (𝓝 (1/Real.sqrt 2))) :
    Tendsto (fun n => g (n+1)/g n) atTop (𝓝 alpha) := by
  let f : ℕ → ℝ := fun n => g n / alpha^n
  let c : ℝ := 1/Real.sqrt 2
  have h' : Tendsto f atTop (𝓝 c) := h
  have hshift : Tendsto (fun n => f (n+1)) atTop (𝓝 c) :=
    h'.comp (tendsto_add_atTop_nat 1)
  have hc : c≠0 := by dsimp [c]; positivity
  have hh := (hshift.div h' hc).const_mul alpha
  have hα : 0<alpha := by linarith [alpha_gt_two]
  have heq : (fun n => alpha*(f (n+1)/f n)) = (fun n => g (n+1)/g n) := by
    funext n
    dsimp [f]
    rw [pow_succ]
    by_cases hz : g n=0
    · simp [hz]
    · field_simp [ne_of_gt hα, pow_ne_zero _ (ne_of_gt hα), hz]
  change Tendsto (fun n => alpha*(f (n+1)/f n)) atTop (𝓝 (alpha*(c/c))) at hh
  rw [heq,div_self hc,mul_one] at hh
  exact hh

#print axioms ratio_limit_of_normalized
end GapsetGrowth
